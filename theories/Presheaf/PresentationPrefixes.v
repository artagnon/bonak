(** * Presentations as sequential limits

    Each prefix stores one row of objects, one of faces and one of
    exchange laws. A new slot depends on at most the two preceding
    levels. The initial unit slots align the lengths of the rows. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT Equiv Funext HSet Limit.
From Bonak.Presheaf Require Import Presentation.
Import Logic.EqNotations Limit.Rows.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Section FacePrefixes.
Context (A : HSet).

Definition FaceMaps n (Y X : HSet) := forall q, q <= n -> A -> X -> Y.

Definition Exchange n {Z Y X} (f : FaceMaps n Z Y) (g : FaceMaps n.+1 Y X) :=
  forall q (i : q <= n) r (j : r <= q) (a b : A) (x : X),
    f q i a (g r (j ↕ ↑ i) b x) = f r (j ↕ i) b (g q.+1 (⇑ i) a x).

Definition FaceSlot n : values HSet n.+1 -> Type :=
  match n as k return values HSet k.+1 -> Type with
  | 0 => fun _ => unit
  | k.+1 => fun x => FaceMaps k x.1.2 x.2
  end.

Definition FaceRow := Row (shorten HSet) FaceSlot.

Definition WithFaces n := {x : values HSet n &T FaceRow n x}.

Definition dropFaces n (t : WithFaces n.+1) : WithFaces n := (t.1.1; t.2.1).

Definition ExchangeSlot n : WithFaces n.+1 -> Type :=
  match n as k return WithFaces k.+1 -> Type with
  | k.+2 => fun t =>
      @Exchange k t.1.1.1.2 t.1.1.2 t.1.2 t.2.1.2 t.2.2
  | _ => fun _ => unit
  end.

Definition ExchangeRow := Row dropFaces ExchangeSlot.

(** A prefix of length [n] contains the levels strictly below [n].
    The empty prefix has no cells, face maps or exchange laws. *)
Definition PresentationPrefix n := {t : WithFaces n &T ExchangeRow n t}.

Definition dropPresentation n (t : PresentationPrefix n.+1) : PresentationPrefix n :=
  (dropFaces n t.1; t.2.1).

Local Definition FaceFamily (O : nat -> HSet) := forall n, FaceMaps n (O n) (O n.+1).

Local Definition ExchangeFamily (O : nat -> HSet) (f : FaceFamily O) :=
  forall n, @Exchange n (O n) (O n.+1) (O n.+2) (f n) (f n.+1).

Local Definition faceLimit : {O : nat -> HSet &T FaceFamily O}
  ≃ SequentialLimit WithFaces dropFaces.
Proof.
  refine (appendRow (valueLimit HSet) FaceSlot FaceFamily _).
  intro O.
  now exact (unpad (fun n => FaceSlot n ((valueLimit HSet O).1 n.+1)) (tt; hunit_ext tt)).
Defined.

Local Definition presentationFieldsLimitEquiv :
  {t : {O : nat -> HSet &T FaceFamily O} &T ExchangeFamily t.1 t.2}
    ≃ SequentialLimit PresentationPrefix dropPresentation.
Proof.
  refine (appendRow faceLimit ExchangeSlot (fun t => ExchangeFamily t.1 t.2) _).
  intros [O f].
  pose (Q := fun n => ExchangeSlot n ((faceLimit (O; f)).1 n.+1)).
  now exact (unpad (fun n => Q n.+1) (tt; hunit_ext tt) ⨟ᵉ unpad Q (tt; hunit_ext tt)).
Defined.

Local Definition NewFaces n (t : WithFaces n) (X : HSet) := FaceSlot n (t.1; X).

Local Definition addFaces n (t : WithFaces n) (X : HSet) (f : NewFaces n t X) :
  WithFaces n.+1 := ((t.1; X); (t.2; f)).

Local Definition NewExchanges n (t : PresentationPrefix n) X (f : NewFaces n t.1 X) :=
  ExchangeSlot n (addFaces n t.1 X f).

Local Definition extendPresentation n (t : PresentationPrefix n) X f
  (e : NewExchanges n t X f) : PresentationPrefix n.+1 :=
  (addFaces n t.1 X f; (t.2; e)).

(** One new level supplies a set of cells, the faces into the previous
    level and the exchange laws with its faces, whenever defined. *)
Definition PresentationExtension n (t : PresentationPrefix n) :=
  {X : HSet &T {f : NewFaces n t.1 X &T NewExchanges n t X f}}.

Definition presentationStepEquiv n :
  {t : PresentationPrefix n &T PresentationExtension n t}
    ≃ PresentationPrefix n.+1 :=
  qinvEquiv (fun u => extendPresentation n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (fun t => (dropPresentation n t; (t.1.1.2; (t.1.2.2; t.2.2))))
    (fun _ => eq_refl) (fun _ => eq_refl).

End FacePrefixes.

(** Each infinite presentation restricts to compatible finite
    prefixes. Conversely the last entries recover all its fields. *)
Definition presentationLimitEquiv (A : HSet) :
  νSetPresentation A
    ≃ SequentialLimit (PresentationPrefix A) (dropPresentation A).
Proof.
  refine (_ ⨟ᵉ presentationFieldsLimitEquiv A).
  now exact (qinvEquiv (fun p => ((p.(F0); p.(Face)); p.(FaceCoh)))
    (fun t => Build_νSetPresentation A t.1.1 t.1.2 t.2)
    (fun _ => eq_refl) (fun _ => eq_refl)).
Defined.

(** ** Prefixes with degeneracies

    Each new map satisfies the identity at its own position.
    The preceding degeneracy map, when present, prescribes the
    remaining faces. Two successive degeneracies must commute. *)

Unset Universe Polymorphism.
Set Universe Minimization ToSet.
Set Keyed Unification.

Definition DgnMaps n (X Y : HSet) := forall q, q <= n -> X -> Y.

Section Degeneracies.
Context (A : HSet).

Definition Identity n {X Y} (f : FaceMaps A n X Y) (d : DgnMaps n X Y) :=
  forall q i a x, f q i a (d q i x) = x.

Record Relations n {X Y Z} (f : FaceMaps A n X Y) (g : FaceMaps A n.+1 Y Z)
  (d : DgnMaps n X Y) (e : DgnMaps n.+1 Y Z) := {
  below r q (j : r <= q) (i : q <= n) a x :
    g r (j ↕ ↑ i) a (e q.+1 (⇑ i) x) = d q i (f r (j ↕ i) a x);
  above q (i : q <= n) r (j : r <= q) a x :
    g q.+1 (⇑ i) a (e r (j ↕ ↑ i) x) = d r (j ↕ i) (f q i a x);
  twice r q (j : r <= q) (i : q <= n) x :
    e r (j ↕ ↑ i) (d q i x) = e q.+1 (⇑ i) (d r (j ↕ i) x)
}.

Definition DgnSlot n : PresentationPrefix A n.+1 -> Type :=
  match n as k return PresentationPrefix A k.+1 -> Type with
  | 0 => fun _ => unit
  | k.+1 => fun t => DgnMaps k t.1.1.1.2 t.1.1.2
  end.

Definition DgnRow := Row (dropPresentation A) DgnSlot.

Definition WithDgnMaps n := {t : PresentationPrefix A n &T DgnRow n t}.

Definition dropDgnMaps n (t : WithDgnMaps n.+1) : WithDgnMaps n :=
  (dropPresentation A n t.1; t.2.1).

Definition DgnLawSlot n : WithDgnMaps n.+1 -> Type :=
  match n as k return WithDgnMaps k.+1 -> Type with
  | 0 => fun _ => unit
  | 1 => fun t => @Identity 0 t.1.1.1.1.2 t.1.1.1.2 t.1.1.2.2 t.2.2
  | k.+2 => fun t =>
      {_: @Identity k.+1 t.1.1.1.1.2 t.1.1.1.2 t.1.1.2.2 t.2.2 &T
        @Relations k t.1.1.1.1.1.2 t.1.1.1.1.2 t.1.1.1.2
          t.1.1.2.1.2 t.1.1.2.2 t.2.1.2 t.2.2}
  end.

Definition DgnLawRow := Row dropDgnMaps DgnLawSlot.

Definition DgnPresentationPrefix n := {t : WithDgnMaps n &T DgnLawRow n t}.

Definition dropDgnPresentation n (t : DgnPresentationPrefix n.+1) : DgnPresentationPrefix n :=
  (dropDgnMaps n t.1; t.2.1).

(** Over a fixed presentation prefix, the degeneracy structure consists
    of the degeneracy maps and their laws. When the underlying prefix
    has already grown, only the new maps and laws remain to be added. *)
Definition DgnStructurePrefix n (t : PresentationPrefix A n) :=
  {r : DgnRow n t &T DgnLawRow n (t; r)}.

Definition DgnStructureExtension n (t : PresentationPrefix A n.+1)
  (r : DgnRow n (dropPresentation A n t)) :=
  {d : DgnSlot n t &T DgnLawSlot n (t; (r; d))}.

(** Regroup the last map and its laws into their respective rows. *)
Definition dgnStructureStepEquiv n (t : PresentationPrefix A n.+1) :
  {u : DgnStructurePrefix n (dropPresentation A n t) &T
           DgnStructureExtension n t u.1}
    ≃ DgnStructurePrefix n.+1 t :=
  qinvEquiv (fun z => ((z.1.1; z.2.1); (z.1.2; z.2.2)))
    (fun z => ((z.1.1; z.2.1); (z.1.2; z.2.2)))
    (fun _ => eq_refl) (fun _ => eq_refl).

Local Definition Family (P : νSetPresentation A) :=
  forall n, DgnMaps n (P.(F0) n) (P.(F0) n.+1).

Local Definition dgnLimit : {P : νSetPresentation A &T Family P}
  ≃ SequentialLimit WithDgnMaps dropDgnMaps.
Proof.
  refine (appendRow (presentationLimitEquiv A) DgnSlot Family _). intro P.
  now exact (unpad (fun n => DgnSlot n ((presentationLimitEquiv A P).1 n.+1)) (tt; hunit_ext tt)).
Defined.

Local Definition Fields (u : {P : νSetPresentation A &T Family P}) :=
  forall n, DgnLawSlot n ((dgnLimit u).1 n.+1).

Local Definition readId (u : {P : νSetPresentation A &T Family P}) (h : Fields u) n :
  Identity n (u.1.(Face) n) (u.2 n).
Proof.
  destruct n as [|n].
  - now exact (h 1).
  - now exact (h n.+2).1.
Defined.

Local Definition fields (P : νSetPresentation A) (d : νDgnStructure P) :
  Fields (P; d.(Dgn _)).
Proof.
  intros [|[|n]].
  - now exact tt.
  - now exact (d.(FaceDgnId _) 0).
  - now exact (d.(FaceDgnId _) n.+1;
      {| below := d.(FaceDgnInf _) n; above := d.(FaceDgnSup _) n; twice := d.(DgnDgn _) n |}).
Defined.

Local Definition fromFields (u : {P : νSetPresentation A &T Family P}) (h : Fields u) :
  νDgnStructure u.1 :=
  Build_νDgnStructure u.1 u.2 (fun n => (h n.+2).2.(below _ _ _ _ _))
    (readId u h) (fun n => (h n.+2).2.(above _ _ _ _ _))
    (fun n => (h n.+2).2.(twice _ _ _ _ _)).

(** Extend [presentationLimitEquiv] first by the degeneracy maps and then by
    their laws. The underlying prefix is preserved by projection. *)
Definition dgnPresentationLimitEquiv :
  νDgnSetPresentation A
    ≃ SequentialLimit DgnPresentationPrefix dropDgnPresentation.
Proof.
  refine (_ ⨟ᵉ appendRow dgnLimit DgnLawSlot Fields (fun _ => idEquiv)).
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
