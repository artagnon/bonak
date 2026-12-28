(** The two-level comparison of indexed ν-sets with presentations. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT Equiv Funext HSet Contractible Limit
  Rows SequentialLimit Univalence.
From Bonak.Equiv Require Import Split Window Cells.
From Bonak.νSet Require Import Layer νSet.
From Bonak.Presheaf Require Import Presentation.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Module Direct (A : LayerSig) (Core : νSetSig A).
Module Export C := FacesOn A Core.
Import A Core C.M.

Definition Prefix n := (νSetAt n).(prefix).
Definition Table := WithSwaps arity.
Definition Entry := SwapEntry arity.

Definition top n (X : Prefix n.+2) : DepsCohs2 n 0 :=
  toDepsCohs2 (((νSetAt n).(data) X.1.1).(cohPaintings) X.1.2 X.2).

(** Move all the way to an empty frame. Raising the previous descent
    before adding the last projection makes adjacent cells share the
    same data by reduction. *)
Fixpoint scan n : forall X : Prefix n.+2,
  {D : DepsCohs2 0 n &T Descent (top n X) D}.
Proof.
  destruct n as [|n]; intro X.
  - now exact (top 0 X; here).
  - now exact (_; down (@raise n (top n X.1) X.2 _ _ _ (scan n X.1).2)).
Defined.
Definition front n (X : Prefix n.+2) := (scan n X).1.

Definition frame n (X : Prefix n) := mkFrame (toDepsRestr ((νSetAt n).(data) X).(restrFrames)).
Definition cells n (X : Prefix n.+1) := hsigT (A := frame n X.1) X.2.

Definition faces n (X : Prefix n.+2) :
  Maps arity n (cells n X.1) (cells n.+1 X) :=
  fun q _ a x => faceDown (top n X) (n - q) a x.1.

Definition Tuple n (X : Prefix n.+2) :=
  forall q, q <= n.+1 -> arity -> cells n.+1 X.
Definition Compatible n (X : Prefix n.+2) (f : Tuple n X) :=
  forall q (i : q <= n) r (j : r <= q) a b,
    faces n X q i a (f r (j ↕ ↑ i) b) =
    faces n X r (j ↕ i) b (f (S q) (⇑ i) a).
Definition Match n (X : Prefix n.+2) := {f : Tuple n X &T Compatible n X f}.

Definition strip {k} (D : DepsCohs 0 k) :
  Total D ≃ mkPainting D.(_extraDeps) tt.
Proof.
  unshelve refine (qinvEquiv _ (fun x => (tt; x)) _ _).
  - intros [[] x]. now exact x.
  - now intros [[] x].
  - now intros.
Defined.

Definition collapse {n} (D : DepsCohs2 0 n) : Result D ≃ Boundary D tt.
Proof.
  unshelve refine (qinvEquiv _ (fun b => (tt; b)) _ _).
  - intros [[] b]. now exact b.
  - now intros [[] b].
  - now intros.
Defined.

Section BoundaryComparison.
Context (n : nat) (X : Prefix n.+2).
Let D := front n X.
Let c := (scan n X).2.
Let lo := lower c ⨟ᵉ strip D.(_depsCohs).
Let hi := upper c ⨟ᵉ strip (up D).

Lemma square q (i : q <= n) a (x : cells n.+1 X) :
  lo (faces n X q i a x) = mkRestrPainting D.(_extraDepsCohs) q i a tt (hi x).
Proof.
  refine (f_equal (strip D.(_depsCohs)) (faceSquare c q i a x) • _).
  unfold hi, compEquiv. cbn [eqvFun].
  now destruct (upper c x) as [[] y].
Qed.

Definition paint : Tuple n X ≃ Faces (up D) tt :=
  piEquiv (fun q => sPiEquiv (fun i => piEquiv (fun a => hi))).

Lemma compatibleUnique f (x y : Compatible n X f) : x = y.
Proof.
  apply functional_extensionality_dep. intro q. apply spropFunext. intro i.
  apply functional_extensionality_dep. intro r. apply spropFunext. intro j.
  apply functional_extensionality_dep. intro a. apply functional_extensionality_dep. intro b.
  now exact ((cells n X.1).(UIP)).
Qed.

(** Applying the cell equivalences to the faces preserves and reflects
    every exchange by [square]. Proofs of the exchanges agree by UIP. *)
Definition paintBoundary : Match n X ≃ Boundary D tt.
Proof.
  refine (sigTEquiv paint _). intro f.
  unshelve refine (qinvEquiv _ _ (fun _ => compatibleUnique _ _ _) _).
  - intros h q i r j a b.
    now exact (eq_sym (square q i a (f r (j ↕ ↑ i) b)) • f_equal lo (h q i r j a b)
      • square r (j ↕ i) b (f (S q) (⇑ i) a)).
  - intros h q i r j a b. apply (eqvInj lo).
    now exact (square q i a (f r (j ↕ ↑ i) b) • h q i r j a b
      • eq_sym (square r (j ↕ i) b (f (S q) (⇑ i) a))).
  - intro h. apply functional_extensionality_dep. intro q. apply spropFunext. intro i.
    apply functional_extensionality_dep. intro r. apply spropFunext. intro j.
    apply functional_extensionality_dep. intro a. apply functional_extensionality_dep. intro b.
    now exact ((mkPainting D.(_depsCohs).(_extraDeps) tt).(UIP)).
Defined.

Definition boundary : frame n.+2 X ≃ Match n X :=
  matching c ⨟ᵉ collapse D ⨟ᵉ paintBoundary⁻¹.

Lemma boundaryFace (F : frame n.+2 X -> HSet) (x : hsigT F) q (i : q <= n.+1) a :
  (boundary x.1).1 q i a = faces n.+1 (X; F) q i a x.
Proof.
  apply (eqvInj hi).
  pose (ev := fun b : Boundary D tt => b.1 q i a).
  refine (f_equal ev (secEq paintBoundary (collapse D (matching c x.1))) • _).
  refine (f_equal (fun b => ev (collapse D b)) (@readFlatten n (top n X) F 0 n D c x) • _).
  pose proof (faceSquare (down (@raise n (top n X) F 0 n D c)) q i a x) as h.
  rewrite lowerRaise, upperRaise in h.
  refine (_ • eq_sym (f_equal (strip (up D)) h)).
  now destruct (@flatten n (top n X) F 0 n D c x) as [[] y].
Qed.
End BoundaryComparison.

Definition swaps n (X : Prefix n.+3) :
  Exchange arity n (faces n X.1) (faces n.+1 X).
Proof.
  intros q i r j a b x.
  rewrite <- (boundaryFace n X.1 X.2 x r (j ↕ ↑ i) b),
    <- (boundaryFace n X.1 X.2 x q.+1 (⇑ i) a).
  now exact ((boundary n X.1 x.1).2 q i r j a b).
Defined.

Fixpoint objects n : Prefix n -> values HSet n :=
  match n as k return Prefix k -> values HSet k with
  | 0 => fun _ => tt
  | S k => fun X => (objects k X.1; cells k X)
  end.

Fixpoint maps n : forall X : Prefix n, FaceRow arity n (objects n X).
Proof.
  destruct n as [|n]; intro X.
  - now exact tt.
  - refine (maps n X.1; _). destruct n as [|n].
    + now exact tt.
    + now exact (faces n X).
Defined.

Fixpoint laws n : forall X : Prefix n, SwapRow arity n (objects n X; maps n X).
Proof.
  destruct n as [|n]; intro X.
  - now exact tt.
  - refine (laws n X.1; _). destruct n as [|[|n]].
    + now exact tt.
    + now exact tt.
    + now exact (swaps n X).
Defined.

Definition table n (X : Prefix n) : Table n := ((objects n X; maps n X); laws n X).

Definition row n (X : Prefix n) (F : mkExtensionType (C := νSetAt n) X) :
  Entry n (table n X) :=
  let t := table n.+1 (X; F) in (t.1.1.2; (t.1.2.2; t.2.2)).

(** The equivalence on one extension. Classifying a filler family gives
    a total space with a map to frames. Mapping each frame to its boundary
    and transposing arguments gives the face maps of the new level. *)
Definition transpose n (X : Prefix n.+2) :
  {T : HSet &T T -> Match n X} ≃ Entry n.+2 (table n.+2 X).
Proof.
  apply sigTEquivSnd. intro T.
  now exact (qinvEquiv (fun f => (fun q i a x => (f x).1 q i a;
      fun q i r j a b x => (f x).2 q i r j a b))
    (fun t x => (fun q i a => t.1 q i a x; fun q i r j a b => t.2 q i r j a b x))
    (fun _ => eq_refl) (fun _ => eq_refl)).
Defined.

Definition atLevel {B : HSet} {Y : Type} (e : B ≃ Y) :
  (B -> HSet) ≃ {T : HSet &T T -> Y} :=
  hsetFamilyMapEquiv B ⨟ᵉ sigTEquivSnd (fun T : HSet => piEquiv (fun _ : T => e)).

Definition higher n (X : Prefix n.+2) : IsEquiv (row n.+2 X).
Proof.
  refine (changeMap (atLevel (boundary n X) ⨟ᵉ transpose n X) _ _).
  intro F. apply (eqvInj (transpose n X)⁻¹).
  refine (retEq (transpose n X) _ • _).
  refine (= eq_refl; _). apply functional_extensionality. intro x.
  unshelve refine (= _; _).
  - apply functional_extensionality_dep. intro q. apply spropFunext. intro i.
    apply functional_extensionality_dep. intro a. now exact (boundaryFace n X F x q i a).
  - now apply compatibleUnique.
Defined.

Definition empty (X : Prefix 0) : IsEquiv (row 0 X).
Proof.
  unshelve epose (e := _ : {T : HSet &T T -> frame 0 X} ≃ Entry 0 (table 0 X)).
  { refine (qinvEquiv (fun t => (t.1; (tt; tt))) (fun u => (u.1; fun _ => tt)) _ _).
    - intros [T f]. refine (= eq_refl; _). apply functional_extensionality. intro x. now apply hunit_ext.
    - now intros [T [[] []]]. }
  now exact (hsetFamilyMapEquiv (frame 0 X) ⨟ᵉ e).(eqvIsEquiv).
Defined.

Definition first (X : Prefix 1) : IsEquiv (row 1 X).
Proof.
  unshelve epose (e := _ : frame 1 X ≃ (arity -> cells 0 X)).
  { unshelve refine (qinvEquiv (fun d a => (tt; nth d.2 a)) _ _ _).
    - intro f. refine (tt; lam _). intro a. now destruct (f a) as [[] y].
    - intros [[] l]. refine (= eq_refl; _). now exact (retEq (components _) l).
    - intro f. apply functional_extensionality_dep. intro a. rewrite nth_lam.
      now destruct (f a) as [[] y]. }
  unshelve epose (v := _ : {T : HSet &T T -> arity -> cells 0 X} ≃ Entry 1 (table 1 X)).
  { apply sigTEquivSnd. intro T.
    refine (qinvEquiv (fun f => (fun _ _ a x => f x a; tt))
      (fun t x a => t.1 0 leR_O a x) (fun _ => eq_refl) _).
    intros [g []]. unshelve refine (= _; _).
    - apply functional_extensionality_dep. intros [|q].
      + now reflexivity.
      + apply spropFunext. intro i. now destruct (leR_O_contra i).
    - now apply hunit_ext. }
  refine (changeMap (atLevel e ⨟ᵉ v) _ _).
  intro F. refine (= eq_refl; _). unshelve refine (= _; _).
  - apply functional_extensionality_dep. intros [|q].
    + now reflexivity.
    + apply spropFunext. intro i. now destruct (leR_O_contra i).
  - now apply hunit_ext.
Defined.

Definition rowEquivalence n (X : Prefix n) : IsEquiv (row n X).
Proof.
  destruct n as [|[|n]].
  - now apply empty.
  - now apply first.
  - now apply higher.
Defined.

Fixpoint finite n : IsEquiv (table n).
Proof.
  destruct n as [|n].
  - unshelve refine (Build_IsEquiv _ _ _ (fun _ => tt) _ (fun _ => tt) _).
    + now intros [].
    + now intros [[[] []] []].
  - now exact (sigTEquiv {|eqvFun := table n; eqvIsEquiv := finite n|}
        (B' := Entry n) (fun X => {|eqvFun := row n X; eqvIsEquiv := rowEquivalence n X|})
      ⨟ᵉ swapStep arity n).(eqvIsEquiv).
Defined.

(** Deleting the last entry in every row computes to the table of the
    preceding prefix. The square at each bond thus commutes by reflexivity. *)
Definition indexedPresentation : νSets ≃ νSetPresentation arity :=
  limitEquiv (T := νSetChain) tt (tt; hunit_ext tt)
    ⨟ᵉ (sequentialLimitEquiv (fun n => @bond νSetChain n)
      (dropSwaps arity) (fun n => {|eqvFun := table n; eqvIsEquiv := finite n|})
      (fun _ _ => eq_refl) ⨟ᵉ (setRows arity)⁻¹).

Definition presheafνSetsEquiv := indexedPresentation⁻¹.
Definition presheafEqνSets : νSetPresentation arity = νSets := ua presheafνSetsEquiv.

End Direct.
