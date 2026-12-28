(** Finite presentations with degeneracies. Each new map into the top
    level satisfies one identity at its own position. As soon as there
    is a preceding degeneracy map, the other faces are prescribed by
    that map, and two successive degeneracies must commute. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT HSet Equiv Funext Rows SequentialLimit.
From Bonak.Equiv Require Import Window.
From Bonak.Presheaf Require Import Presentation.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Definition Deg n (X Y : HSet) := forall q, q <= n -> X -> Y.

Section Degeneracies.
Context (A : HSet).
Local Abbreviation Table := (WithSwaps A).
Local Abbreviation truncate := (dropSwaps A).
Local Abbreviation Faces := (Maps A).

Definition Identity n {X Y} (f : Faces n X Y) (d : Deg n X Y) :=
  forall q i a x, f q i a (d q i x) = x.

Record Relations n {X Y Z} (f : Faces n X Y) (g : Faces n.+1 Y Z)
  (d : Deg n X Y) (e : Deg n.+1 Y Z) := {
  below r q (j : r <= q) (i : q <= n) a x :
    g r (j ↕ ↑ i) a (e q.+1 (⇑ i) x) = d q i (f r (j ↕ i) a x);
  above q (i : q <= n) r (j : r <= q) a x :
    g q.+1 (⇑ i) a (e r (j ↕ ↑ i) x) = d r (j ↕ i) (f q i a x);
  twice r q (j : r <= q) (i : q <= n) x :
    e r (j ↕ ↑ i) (d q i x) = e q.+1 (⇑ i) (d r (j ↕ i) x)
}.

Definition DegSlot n : Table n.+1 -> Type :=
  match n as k return Table k.+1 -> Type with
  | 0 => fun _ => unit
  | S k => fun t => Deg k t.1.1.1.2 t.1.1.2
  end.
Definition DegRow := Row truncate DegSlot.
Definition WithDeg n := {t : Table n &T DegRow n t}.
Definition dropDeg n (t : WithDeg n.+1) : WithDeg n := (truncate n t.1; t.2.1).

Definition LawSlot n : WithDeg n.+1 -> Type :=
  match n as k return WithDeg k.+1 -> Type with
  | 0 => fun _ => unit
  | 1 => fun t => @Identity 0 t.1.1.1.1.2 t.1.1.1.2 t.1.1.2.2 t.2.2
  | S (S k) => fun t =>
      {_: @Identity k.+1 t.1.1.1.1.2 t.1.1.1.2 t.1.1.2.2 t.2.2 &T
        @Relations k t.1.1.1.1.1.2 t.1.1.1.1.2 t.1.1.1.2
          t.1.1.2.1.2 t.1.1.2.2 t.2.1.2 t.2.2}
  end.

Definition LawRow := Row dropDeg LawSlot.
Definition Full n := {t : WithDeg n &T LawRow n t}.
Definition dropFull n (t : Full n.+1) : Full n := (dropDeg n t.1; t.2.1).

Definition DegEntry n (t : Table n.+1) (r : DegRow n (truncate n t)) :=
  {d : DegSlot n t &T LawSlot n (t; (r; d))}.

Definition Family (P : νSetPresentation A) := forall n, Deg n (P.(F0) n) (P.(F0) n.+1).
Definition degLimit : {P : νSetPresentation A &T Family P}
    ≃ SequentialLimit WithDeg dropDeg.
Proof.
  refine (appendRow (setRows A) DegSlot Family _). intro P.
  now exact (unpad (fun n => DegSlot n ((setRows A P).1 n.+1)) (tt; hunit_ext tt)).
Defined.

Definition Fields (u : {P : νSetPresentation A &T Family P}) :=
  forall n, LawSlot n ((degLimit u).1 n.+1).

Definition readId (u : {P : νSetPresentation A &T Family P}) (h : Fields u) n :
  Identity n (u.1.(Face) n) (u.2 n).
Proof.
  destruct n as [|n].
  - now exact (h 1).
  - now exact (h n.+2).1.
Defined.

Definition fields (P : νSetPresentation A) (d : νDgnStructure P) :
  Fields (P; d.(Dgn _)).
Proof.
  intros [|[|n]].
  - now exact tt.
  - now exact (d.(FaceDgnId _) 0).
  - now exact (d.(FaceDgnId _) n.+1;
      {| below := d.(FaceDgnInf _) n; above := d.(FaceDgnSup _) n; twice := d.(DgnDgn _) n |}).
Defined.

Definition fromFields (u : {P : νSetPresentation A &T Family P}) (h : Fields u) :
  νDgnStructure u.1 :=
  Build_νDgnStructure u.1 u.2 (fun n => (h n.+2).2.(below _ _ _ _ _))
    (readId u h) (fun n => (h n.+2).2.(above _ _ _ _ _))
    (fun n => (h n.+2).2.(twice _ _ _ _ _)).

Definition dgnRows : νDgnSetPresentation A ≃ SequentialLimit Full dropFull.
Proof.
  refine (_ ⨟ᵉ appendRow degLimit LawSlot Fields (fun _ => idEquiv)).
  refine (qinvEquiv (fun z => ((z.1; z.2.(Dgn _)); fields z.1 z.2))
    (fun t => (t.1.1; fromFields t.1 t.2)) _ _).
  - intros [P [d inf mid sup dd]].
    assert (e : readId (P; d) (fields P (Build_νDgnStructure P d inf mid sup dd)) = mid).
    { apply functional_extensionality_dep. now intros [|n]. }
    refine (= eq_refl; _). unfold fromFields. now rewrite e.
  - intros [u h]. refine (= eq_refl; _).
    apply functional_extensionality_dep. intros [|[|n]].
    + now apply hunit_ext.
    + now reflexivity.
    + now reflexivity.
Defined.
End Degeneracies.
