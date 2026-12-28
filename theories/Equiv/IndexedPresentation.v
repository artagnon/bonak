(** Equivalence of indexed ν-sets and face presentations.

    The matching object identifies a frame with its compatible faces.
    Each indexed extension then gives one new presentation entry.
    The finite equivalences commute with truncation by computation. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT Equiv Funext HSet Limit Univalence.
From Bonak.Equiv Require Import FaceSplitting CellFaces.
From Bonak.νSet Require Import Layer νSet.
From Bonak.Presheaf Require Import Presentation PresentationPrefixes.

Import Limit.Rows.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Module IndexedPresentation (A : LayerSig) (Core : νSetSig A).
Module Export C := CellFaces A Core.
Import A Core C.M.

Definition Prefix n := (νSetAt n).(prefix).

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
  - now exact (_; down (@raiseDescent n (top n X.1) X.2 _ _ _ (scan n X.1).2)).
Defined.

Definition frame n (X : Prefix n) := mkFrame (toDepsRestr ((νSetAt n).(data) X).(restrFrames)).

Definition cells n (X : Prefix n.+1) := {d : frame n X.1 & X.2 d}.

Definition faces n (X : Prefix n.+2) :
  FaceMaps arity n (cells n X.1) (cells n.+1 X) :=
  fun q _ a x => faceDown (top n X) (n - q) a x.1.

(** A proposed boundary assigns a cell to each face position and
    label. For [r <= q], the faces at [r] and [q.+1] must agree on
    their common face. Taking face [r] first shifts [q.+1] to [q],
    whereas taking face [q.+1] first leaves [r] unchanged. *)
Definition FaceTuple n (X : Prefix n.+2) :=
  forall q, q <= n.+1 -> arity -> cells n.+1 X.

Definition Compatible n (X : Prefix n.+2) (f : FaceTuple n X) :=
  forall q (i : q <= n) r (j : r <= q) a b,
    faces n X q i a (f r (j ↕ ↑ i) b) =
    faces n X r (j ↕ i) b (f q.+1 (⇑ i) a).

Definition MatchingObject n (X : Prefix n.+2) := {f : FaceTuple n X &T Compatible n X f}.

Local Definition strip {k} (D : DepsCohs 0 k) :
  mkCell D ≃ mkPainting D.(_extraDeps) tt.
Proof.
  unshelve refine (qinvEquiv _ (fun x => (tt; x)) _ _).
  - intros [[] x]. now exact x.
  - now intros [[] x].
  - now intros.
Defined.

Local Definition collapse {n} (D : DepsCohs2 0 n) : MatchingData D ≃ Boundary D tt.
Proof.
  unshelve refine (qinvEquiv _ (fun b => (tt; b)) _ _).
  - intros [[] b]. now exact b.
  - now intros [[] b].
  - now intros.
Defined.

Section BoundaryComparison.
Context (n : nat) (X : Prefix n.+2).
Let D := (scan n X).1.
Let c := (scan n X).2.
Let lo := lowerCellEquiv c ⨟ᵉ strip D.(_depsCohs).
Let hi := upperCellEquiv c ⨟ᵉ strip (upperDeps D).

Local Lemma restrictionSquare q (i : q <= n) a (x : cells n.+1 X) :
  lo (faces n X q i a x) = mkRestrPainting D.(_extraDepsCohs) q i a tt (hi x).
Proof.
  refine (f_equal (strip D.(_depsCohs)) (faceSquare c q i a x) • _).
  unfold hi, compEquiv. cbn [eqvFun].
  now destruct (upperCellEquiv c x) as [[] y].
Qed.

Local Definition faceTupleEquiv : FaceTuple n X ≃ Faces (upperDeps D) tt :=
  piEquiv (fun q => sPiEquiv (fun i => piEquiv (fun a => hi))).

Lemma compatibleUnique f (x y : Compatible n X f) : x = y.
Proof.
  apply functional_extensionality_dep. intro q. apply spropFunext. intro i.
  apply functional_extensionality_dep. intro r. apply spropFunext. intro j.
  apply functional_extensionality_dep. intro a. apply functional_extensionality_dep. intro b.
  now exact ((cells n X.1).(UIP)).
Qed.

(** Applying the cell equivalences to the faces preserves and reflects
    every exchange by [restrictionSquare]. Proofs of the exchanges agree by UIP. *)
Local Definition boundaryEquiv : MatchingObject n X ≃ Boundary D tt.
Proof.
  refine (sigTEquiv faceTupleEquiv _). intro f.
  unshelve refine (qinvEquiv _ _ (fun _ => compatibleUnique _ _ _) _).
  - intros h q i r j a b.
    now exact (eq_sym (restrictionSquare q i a (f r (j ↕ ↑ i) b)) • f_equal lo (h q i r j a b)
      • restrictionSquare r (j ↕ i) b (f q.+1 (⇑ i) a)).
  - intros h q i r j a b. apply (eqvInj lo).
    now exact (restrictionSquare q i a (f r (j ↕ ↑ i) b) • h q i r j a b
      • eq_sym (restrictionSquare r (j ↕ i) b (f q.+1 (⇑ i) a))).
  - intro h. apply functional_extensionality_dep. intro q. apply spropFunext. intro i.
    apply functional_extensionality_dep. intro r. apply spropFunext. intro j.
    apply functional_extensionality_dep. intro a. apply functional_extensionality_dep. intro b.
    now exact ((mkPainting D.(_depsCohs).(_extraDeps) tt).(UIP)).
Defined.

(** At the end of the descent, the remaining partial frame is [tt].
    [collapse] forgets it. The inverse of [boundaryEquiv] then turns
    the compatible paintings into a tuple of cells with the same
    exchange laws. *)
Definition boundary : frame n.+2 X ≃ MatchingObject n X :=
  matchingEquiv c ⨟ᵉ collapse D ⨟ᵉ boundaryEquiv⁻¹.

(** Reading a component of the matching object gives the actual
    indexed face of the cell. [cellBoundary] follows the cell through
    the descent, and [faceSquare] commutes restriction with moving a
    layer from the frame to the painting. This lets us read the
    exchange law for [faces] directly from the matching object. *)
Lemma boundaryFace (F : frame n.+2 X -> HSet) (x : {d & F d}) q (i : q <= n.+1) a :
  (boundary x.1).1 q i a = faces n.+1 (X; F) q i a x.
Proof.
  apply (eqvInj hi).
  pose (ev := fun b : Boundary D tt => b.1 q i a).
  refine (f_equal ev (secEq boundaryEquiv (collapse D (matchingEquiv c x.1))) • _).
  refine (f_equal (fun b => ev (collapse D b)) (@cellBoundary n (top n X) F 0 n D c x) • _).
  pose proof (faceSquare (down (@raiseDescent n (top n X) F 0 n D c)) q i a x) as h.
  rewrite lowerCellRaise, upperCellRaise in h.
  refine (_ • eq_sym (f_equal (strip (upperDeps D)) h)).
  now destruct (@cellEquiv n (top n X) F 0 n D c x) as [[] y].
Qed.
End BoundaryComparison.

Definition faceExchange n (X : Prefix n.+3) :
  Exchange arity n (faces n X.1) (faces n.+1 X).
Proof.
  intros q i r j a b x.
  rewrite <- (boundaryFace n X.1 X.2 x r (j ↕ ↑ i) b),
    <- (boundaryFace n X.1 X.2 x q.+1 (⇑ i) a).
  now exact ((boundary n X.1 x.1).2 q i r j a b).
Defined.

Fixpoint cellRow n : Prefix n -> values HSet n :=
  match n as k return Prefix k -> values HSet k with
  | 0 => fun _ => tt
  | S k => fun X => (cellRow k X.1; cells k X)
  end.

Fixpoint faceRow n : forall X : Prefix n, FaceRow arity n (cellRow n X).
Proof.
  destruct n as [|n]; intro X.
  - now exact tt.
  - refine (faceRow n X.1; _). destruct n as [|n].
    + now exact tt.
    + now exact (faces n X).
Defined.

Fixpoint exchangeRow n : forall X : Prefix n, ExchangeRow arity n (cellRow n X; faceRow n X).
Proof.
  destruct n as [|n]; intro X.
  - now exact tt.
  - refine (exchangeRow n X.1; _). destruct n as [|[|n]].
    + now exact tt.
    + now exact tt.
    + now exact (faceExchange n X).
Defined.

Definition prefixToPresentation n (X : Prefix n) :
  PresentationPrefix arity n :=
  ((cellRow n X; faceRow n X); exchangeRow n X).

(** Read just the newest entry of each row. The earlier entries
    already form [prefixToPresentation n X]. *)
Definition extensionMap n (X : Prefix n) (F : mkExtensionType (C := νSetAt n) X) :
  PresentationExtension arity n (prefixToPresentation n X) :=
  let t := prefixToPresentation n.+1 (X; F) in (t.1.1.2; (t.1.2.2; t.2.2)).

(** A map from [T] to the matching object gives a tuple of faces
    for each cell. Interchanging the cell and face arguments gives
    one map out of [T] for each position and label. Compatibility of
    each tuple becomes the exchange law for those maps. *)
Local Definition transpose n (X : Prefix n.+2) :
  {T : HSet &T T -> MatchingObject n X}
    ≃ PresentationExtension arity n.+2 (prefixToPresentation n.+2 X).
Proof.
  apply sigTEquivSnd. intro T.
  now exact (qinvEquiv (fun f => (fun q i a x => (f x).1 q i a;
      fun q i r j a b x => (f x).2 q i r j a b))
    (fun t x => (fun q i a => t.1 q i a x; fun q i r j a b => t.2 q i r j a b x))
    (fun _ => eq_refl) (fun _ => eq_refl)).
Defined.

(** A filler family [F] over [B] gives a total space of cells
    [(b; x)] with [x : F b]. The fibre of the projection over [b]
    recovers [F b]. Postcomposing the projection with [e] expresses
    the same data as a set equipped with a map to [Y]. *)
Local Definition atLevel {B : HSet} {Y : Type} (e : B ≃ Y) :
  (B -> HSet) ≃ {T : HSet &T T -> Y} :=
  hsetFamilyMapEquiv B ⨟ᵉ sigTEquivSnd (fun T : HSet => piEquiv (fun _ : T => e)).

(** For at least two face positions, take [B] to be the set of frames
    and [Y] the matching object. We need the composite of [atLevel]
    and [transpose] to agree with [extensionMap] on every family.
    Both give the same total space. Their face maps agree by
    [boundaryFace], and the compatibility proofs agree because the
    exchange equations are equalities in sets. *)
Local Definition higherExtension n (X : Prefix n.+2) : IsEquiv (extensionMap n.+2 X).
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

Local Definition initialExtension (X : Prefix 0) : IsEquiv (extensionMap 0 X).
Proof.
  unshelve epose (e := _ : {T : HSet &T T -> frame 0 X}
    ≃ PresentationExtension arity 0 (prefixToPresentation 0 X)).
  { refine (qinvEquiv (fun t => (t.1; (tt; tt))) (fun u => (u.1; fun _ => tt)) _ _).
    - intros [T f]. refine (= eq_refl; _). apply functional_extensionality. intro x.
      now apply hunit_ext.
    - now intros [T [[] []]]. }
  now exact (hsetFamilyMapEquiv (frame 0 X) ⨟ᵉ e).(eqvIsEquiv).
Defined.

Local Definition firstExtension (X : Prefix 1) : IsEquiv (extensionMap 1 X).
Proof.
  unshelve epose (e := _ : frame 1 X ≃ (arity -> cells 0 X)).
  { unshelve refine (qinvEquiv (fun d a => (tt; nth d.2 a)) _ _ _).
    - intro f. refine (tt; lam _). intro a. now destruct (f a) as [[] y].
    - intros [[] l]. refine (= eq_refl; _). now exact (retEq (layerComponents _) l).
    - intro f. apply functional_extensionality_dep. intro a. rewrite nth_lam.
      now destruct (f a) as [[] y]. }
  unshelve epose (v := _ : {T : HSet &T T -> arity -> cells 0 X}
    ≃ PresentationExtension arity 1 (prefixToPresentation 1 X)).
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

(** At length zero there are no faces. At length one there is
    one face position per label and no exchange law. *)
Local Definition extensionIsEquiv n (X : Prefix n) : IsEquiv (extensionMap n X).
Proof.
  destruct n as [|[|n]].
  - now apply initialExtension.
  - now apply firstExtension.
  - now apply higherExtension.
Defined.

(** Both empty prefixes are contractible. At a successor, a prefix
    is a dependent pair of a shorter prefix and an extension over it.
    [sigTEquiv] combines the induction hypothesis on the first
    component with [extensionIsEquiv] on the second. Appending the
    resulting cells, faces and laws to their rows computes to
    [prefixToPresentation] on the extended prefix. *)
Fixpoint prefixToPresentationIsEquiv n : IsEquiv (prefixToPresentation n).
Proof.
  destruct n as [|n].
  - unshelve refine (Build_IsEquiv _ _ _ (fun _ => tt) _ (fun _ => tt) _).
    + now intros [].
    + now intros [[[] []] []].
  - now exact (sigTEquiv (B' := PresentationExtension arity n)
      {|eqvFun := prefixToPresentation n; eqvIsEquiv := prefixToPresentationIsEquiv n|}
      (fun X => {|eqvFun := extensionMap n X; eqvIsEquiv := extensionIsEquiv n X|})
      ⨟ᵉ presentationStepEquiv arity n).(eqvIsEquiv).
Defined.

Definition prefixPresentationEquiv n :
  Prefix n ≃ PresentationPrefix arity n :=
  {|eqvFun := prefixToPresentation n; eqvIsEquiv := prefixToPresentationIsEquiv n|}.

(** Deleting the last entry in every row computes to the presentation of the
    preceding prefix. The square at each bond thus commutes by reflexivity. *)
Definition indexedPresentationEquiv : νSets ≃ νSetPresentation arity :=
  limitEquiv (T := νSetChain) tt (tt; hunit_ext tt)
    ⨟ᵉ (sequentialLimitEquiv (fun n => @bond νSetChain n) (dropPresentation arity)
          prefixPresentationEquiv (fun _ _ => eq_refl)
        ⨟ᵉ (presentationLimitEquiv arity)⁻¹).

Definition presheafνSetsEquiv := indexedPresentationEquiv⁻¹.

Definition presheafEqνSets : νSetPresentation arity = νSets := ua presheafνSetsEquiv.

End IndexedPresentation.
