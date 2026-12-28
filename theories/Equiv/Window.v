(** Finite presentations assembled by adjacent levels. Objects, faces,
    and exchanges are stored in successive rows. The last two levels
    of each prefix determine the type of the next entry. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT Contractible Equiv Funext HSet
  Rows SequentialLimit.
From Bonak.Presheaf Require Import Presentation.
Import Logic.EqNotations.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Section Window.
Context (A : HSet).

Definition Maps n (Y X : HSet) := forall q, q <= n -> A -> X -> Y.
Definition Exchange n {Z Y X} (f : Maps n Z Y) (g : Maps (S n) Y X) :=
  forall q (i : q <= n) r (j : r <= q) (a b : A) (x : X),
    f q i a (g r (j ↕ ↑ i) b x) = f r (j ↕ i) b (g (S q) (⇑ i) a x).

Definition FaceSlot n : values HSet (S n) -> Type :=
  match n as k return values HSet (S k) -> Type with
  | 0 => fun _ => unit
  | S k => fun x => Maps k x.1.2 x.2
  end.
Definition FaceRow := Row (shorten HSet) FaceSlot.
Definition WithFaces n := {x : values HSet n &T FaceRow n x}.
Definition dropFaces n (t : WithFaces (S n)) : WithFaces n := (t.1.1; t.2.1).

Definition SwapSlot n : WithFaces (S n) -> Type :=
  match n as k return WithFaces (S k) -> Type with
  | S (S k) => fun t =>
      @Exchange k t.1.1.1.2 t.1.1.2 t.1.2 t.2.1.2 t.2.2
  | _ => fun _ => unit
  end.
Definition SwapRow := Row dropFaces SwapSlot.
Definition WithSwaps n := {t : WithFaces n &T SwapRow n t}.
Definition dropSwaps n (t : WithSwaps (S n)) : WithSwaps n :=
  (dropFaces n t.1; t.2.1).

Definition FaceFamily (O : nat -> HSet) := forall n, Maps n (O n) (O (S n)).
Definition SwapFamily (O : nat -> HSet) (f : FaceFamily O) :=
  forall n, @Exchange n (O n) (O (S n)) (O (S (S n))) (f n) (f (S n)).

Definition faceLimit : {O : nat -> HSet &T FaceFamily O}
    ≃ SequentialLimit WithFaces dropFaces.
Proof.
  refine (appendRow (valueLimit HSet) FaceSlot FaceFamily _).
  intro O. now exact (unpad (fun n => FaceSlot n ((valueLimit HSet O).1 (S n))) (tt; hunit_ext tt)).
Defined.

Definition swapLimit :
  {t : {O : nat -> HSet &T FaceFamily O} &T SwapFamily t.1 t.2}
    ≃ SequentialLimit WithSwaps dropSwaps.
Proof.
  refine (appendRow faceLimit SwapSlot (fun t => SwapFamily t.1 t.2) _).
  intros [O f].
  pose (Q := fun n => SwapSlot n ((faceLimit (O; f)).1 (S n))).
  now exact (unpad (fun n => Q (S n)) (tt; hunit_ext tt)
    ⨟ᵉ unpad Q (tt; hunit_ext tt)).
Defined.

Definition NewFaces n (t : WithFaces n) (X : HSet) := FaceSlot n (t.1; X).
Definition addFaces n (t : WithFaces n) (X : HSet) (f : NewFaces n t X) :
  WithFaces (S n) := ((t.1; X); (t.2; f)).
Definition NewSwaps n (t : WithSwaps n) X (f : NewFaces n t.1 X) :=
  SwapSlot n (addFaces n t.1 X f).
Definition addSwaps n (t : WithSwaps n) X f (e : NewSwaps n t X f) :
  WithSwaps (S n) := (addFaces n t.1 X f; (t.2; e)).
Definition SwapEntry n (t : WithSwaps n) :=
  {X : HSet &T {f : NewFaces n t.1 X &T NewSwaps n t X f}}.
Definition swapStep n : {t : WithSwaps n &T SwapEntry n t} ≃ WithSwaps (S n) :=
  qinvEquiv (fun u => addSwaps n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (fun t => (dropSwaps n t; (t.1.1.2; (t.1.2.2; t.2.2))))
    (fun _ => eq_refl) (fun _ => eq_refl).

End Window.

Definition setRows (A : HSet) : νSetPresentation A
    ≃ SequentialLimit (WithSwaps A) (dropSwaps A).
Proof.
  refine (_ ⨟ᵉ swapLimit A).
  now exact (qinvEquiv (fun p => ((p.(F0); p.(Face)); p.(FaceCoh)))
    (fun t => Build_νSetPresentation A t.1.1 t.1.2 t.2)
    (fun _ => eq_refl) (fun _ => eq_refl)).
Defined.
