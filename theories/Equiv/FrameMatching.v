(** The matching object of an indexed frame. A boundary records the
    remaining faces and the equations between their restrictions. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT Equiv Funext HSet.
From Bonak.Equiv Require Import FaceSplitting.
From Bonak.νSet Require Import Layer νSet.
Import Logic.EqNotations.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Module FrameMatching (A : LayerSig) (Core : νSetSig A).
Import A Core.

Definition layerComponents (B : arity -> HSet) : Layer B ≃ (forall a, B a).
Proof.
  refine (qinvEquiv nth lam _ _).
  - intro l. apply ext. now apply nth_lam.
  - intro f. apply functional_extensionality_dep. now apply nth_lam.
Defined.

(** Pair a frame with its painting. Moving a layer between them
    changes the grouping of the same data. *)
Definition mkCell {p k} (D : DepsCohs p k) :=
  {d : mkFrame D.(_deps) & mkPainting D.(_extraDeps) d}.

Definition moveLayer {p k} (D : DepsCohs p.+1 k) : mkCell D ≃ mkCell D.(1)%depscohs :=
  qinvEquiv (fun t => (t.1.1; (t.1.2; t.2))) (fun u => ((u.1; u.2.1); u.2.2))
    (fun _ => eq_refl) (fun _ => eq_refl).

(** The upper level contributes the faces. Their exchanges live
    one level below, over the corresponding restricted frames. *)
Definition upperDeps {p k} (D : DepsCohs2 p k) := (mkDepsCohs D).(1)%depscohs.

Definition faceFrame {p k} (D : DepsCohs p k) := mkFrame (mkDepsRestr (depsCohs := D)).(1).

Definition FaceAt {p k} (D : DepsCohs p k) (d : faceFrame D) q (i : q <= k) a :=
  mkPainting D.(_extraDeps) (mkRestrFrame (depsCohs := D) q i a d).

Definition Faces {p k} (D : DepsCohs p k) (d : faceFrame D) :=
  forall q i a, FaceAt D d q i a.

Definition ExchangeAt {p k} (D : DepsCohs2 p k) (d : faceFrame (upperDeps D))
  (f : Faces (upperDeps D) d) q (i : q <= k) r (j : r <= q) (a b : arity) :=
  rew [mkPainting D.(_depsCohs).(_extraDeps)]
    (mkDepsCohs D).(_cohs).2 q i r j a b d in
    mkRestrPainting D.(_extraDepsCohs) q i a _ (f r (j ↕ ↑ i) b) =
    mkRestrPainting D.(_extraDepsCohs) r (j ↕ i) b _ (f q.+1 (⇑ i) a).

Definition Swaps {p k} (D : DepsCohs2 p k) d (f : Faces (upperDeps D) d) :=
  forall q i r j a b, ExchangeAt D d f q i r j a b.

Definition Boundary {p k} (D : DepsCohs2 p k) d := {f : Faces (upperDeps D) d &T Swaps D d f}.

Definition MatchingData {p k} (D : DepsCohs2 p k) := {d : faceFrame (upperDeps D) &T Boundary D d}.

(** Splitting off face zero leaves a layer and a tail in each positive
    face. The exchanges with face zero prescribe every component of
    these layers. [uniqueLayers] contracts the layers together with
    those exchange paths. *)
Section Unroll.
Context {p k} (D : DepsCohs2 p.+1 k).
Let C := D.(1)%depscohs2.
Context (d : faceFrame (upperDeps C)).

(** [ZeroLayer] packages the zero faces as a layer, whereas
    [ZeroFaces] gives its family of components. [layerComponents]
    relates the two representations. *)
Local Definition ZeroLayer := Layer (FaceAt (upperDeps C) d 0 leR_O).

Local Definition PositiveLayers := forall q (i : q <= k.+1) a,
  mkLayer (paintings := (upperDeps D).(_deps).(_paintings))
    (upperDeps D).(_deps).(_restrFrames)
    (mkRestrFrame (depsCohs := upperDeps C) q.+1 (⇑ i) a d).

Local Definition PositiveTails (L : PositiveLayers) := forall q (i : q <= k.+1) a,
  mkPainting (upperDeps D).(_extraDeps)
    (mkRestrFrame (depsCohs := upperDeps C) q.+1 (⇑ i) a d; L q i a).

Local Definition ZeroFaces := forall a, FaceAt (upperDeps C) d 0 leR_O a.

Local Definition SplitFaces := {z : ZeroFaces &T {L : PositiveLayers &T PositiveTails L}}.

Local Definition splitFaces : Faces (upperDeps C) d ≃ SplitFaces.
Proof.
  refine (splitFace (fun q i => forall a, FaceAt (upperDeps C) d q i a) ⨟ᵉ _).
  apply sigTEquivSnd. intro z.
  now exact (qinvEquiv (fun f => (fun q i a => (f q i a).1; fun q i a => (f q i a).2))
    (fun t q i a => (t.1 q i a; t.2 q i a)) (fun _ => eq_refl) (fun _ => eq_refl)).
Defined.

Local Definition LayerLaw (z : ZeroFaces) q (i : q <= k.+1) a
  (v : mkLayer (paintings := (upperDeps D).(_deps).(_paintings))
    (upperDeps D).(_deps).(_restrFrames)
    (mkRestrFrame (depsCohs := upperDeps C) q.+1 (⇑ i) a d)) := forall b,
  rew [mkPainting C.(_depsCohs).(_extraDeps)]
    (mkDepsCohs C).(_cohs).2 q i 0 leR_O a b d in
    mkRestrPainting C.(_extraDepsCohs) q i a _ (z b) = nth v b.

Local Definition ZeroExchanges (z : ZeroFaces) (L : PositiveLayers) :=
  forall q i a, LayerLaw z q i a (L q i a).

Local Definition PositiveExchanges (t : SplitFaces) := forall q (i : q <= k) r (j : r <= q) a b,
  ExchangeAt C d (invEq splitFaces t) q.+1 (⇑ i) r.+1 (⇑ j) a b.

Local Definition SplitExchanges (t : SplitFaces) :=
  {_: ZeroExchanges t.1 t.2.1 &T PositiveExchanges t}.

Local Definition splitBoundary : Boundary C d ≃ {t : SplitFaces &T SplitExchanges t}.
Proof.
  refine (sigTEquiv splitFaces _). intro f.
  now exact (splitExchange (fun q i r j => forall a b, ExchangeAt C d f q i r j a b)).
Defined.

Local Definition forcedLayers (l : ZeroLayer) : PositiveLayers := fun q i a =>
  mkRestrLayer (upperDeps D).(_restrPaintings) (upperDeps D).(_cohs) q i a d l.

Local Definition forcedExchanges (l : ZeroLayer) : ZeroExchanges (nth l) (forcedLayers l) :=
  fun q i a b => eq_sym (nth_lmap _ l b).

Local Lemma uniqueLayers (z : ZeroFaces) : Contr {L : PositiveLayers &T ZeroExchanges z L}.
Proof.
  refine (sigContr (P := fun q l => forall i a, LayerLaw z q i a (l i a)) _). intro q.
  refine (sSigContr (P := fun i l => forall a, LayerLaw z q i a (l a)) _). intro i.
  refine (sigContr (P := LayerLaw z q i) _). intro a.
  now apply (pointFiber (layerComponents _)).
Qed.

Local Definition positiveExchangesEquiv (l : ZeroLayer) (f : Faces (upperDeps D) (d; l)) :
  Swaps D (d; l) f ≃ PositiveExchanges (nth l; (forcedLayers l; f)).
Proof.
  unfold Swaps, PositiveExchanges.
  apply piEquiv. intro q. apply sPiEquiv. intro i.
  apply piEquiv. intro r. apply sPiEquiv. intro j.
  apply piEquiv. intro a. apply piEquiv. intro b.
  now exact (pathOverSet
    (P := mkLayer (paintings := D.(_depsCohs).(_deps).(_paintings))
      D.(_depsCohs).(_deps).(_restrFrames))
    (mkPainting D.(_depsCohs).(_extraDeps))
    ((mkDepsCohs C).(_cohs).2 q.+1 (⇑ i) r.+1 (⇑ j) a b d)
    (mkCohLayer D.(_cohPaintings) (prevCohFrames := (mkDepsCohs C).(_cohs))
      q (Hq := i) r (Hr := j) a b d l)
    (mkRestrPainting D.(_extraDepsCohs) q i a _ (f r (j ↕ ↑ i) b))
    (mkRestrPainting D.(_extraDepsCohs) r (j ↕ i) b _ (f q.+1 (⇑ i) a))).
Defined.

Local Definition RemainingBoundary (z : ZeroFaces)
  (u : {L : PositiveLayers &T ZeroExchanges z L}) :=
  {f : PositiveTails u.1 &T PositiveExchanges (z; (u.1; f))}.

Local Definition reorderExchanges :
  {z : ZeroFaces &T
    {u : {L : PositiveLayers &T ZeroExchanges z L} &T RemainingBoundary z u}}
    ≃ {t : SplitFaces &T SplitExchanges t} :=
  qinvEquiv (fun x => ((x.1; (x.2.1.1; x.2.2.1)); (x.2.1.2; x.2.2.2)))
    (fun y => (y.1.1; ((y.1.2.1; y.2.1); (y.1.2.2; y.2.2))))
    (fun _ => eq_refl) (fun _ => eq_refl).

(** For each positive face, the prescribed components specify a
    point in the target of [layerComponents]. Its fibre is contractible.
    Hence we can evaluate the tails and their remaining exchanges at
    [forcedLayers] and [forcedExchanges] without losing information,
    even though the types of the tails depend on the layers. *)
Local Definition unroll :
  {l : ZeroLayer &T Boundary D (d; l)} ≃ {t : SplitFaces &T SplitExchanges t}.
Proof.
  refine (_ ⨟ᵉ reorderExchanges). refine (sigTEquiv (layerComponents _) _). intro l.
  refine (_ ⨟ᵉ fiberAt (RemainingBoundary (nth l))
    (uniqueLayers (nth l)) (forcedLayers l; forcedExchanges l)).
  now exact (sigTEquivSnd (positiveExchangesEquiv l)).
Defined.
End Unroll.

Local Definition matchingStep {p k} (D : DepsCohs2 p.+1 k) :
  MatchingData D ≃ MatchingData D.(1)%depscohs2.
Proof.
  refine (splitBasePair (Z := fun d l => Boundary D (d; l)) ⨟ᵉ _).
  now exact (sigTEquivSnd (fun d => unroll D d ⨟ᵉ (splitBoundary D d)⁻¹)).
Defined.

Local Definition grow {p k} {D : DepsCohs2 p k} (E : DepsCohs2Extension p k D) :=
  (toDepsCohs2 (mkCohPaintings E)).(1)%depscohs2.

Local Abbreviation ExtensionCell E := (mkCell (upperDeps (grow E))).

Definition readCell {p k} {D : DepsCohs2 p k} (E : DepsCohs2Extension p k D)
  (x : ExtensionCell E) : MatchingData D :=
  (x.1; (fun q i a => mkRestrPainting (grow E).(_extraDepsCohs) q i a x.1 x.2;
         fun q i r j a b => mkCohPainting E q i r j a b x.1 x.2)).

Abbreviation regroup E := (moveLayer (upperDeps (grow E))).

Local Lemma lawsUnique {p k} (D : DepsCohs2 p.+1 k) d t (x y : SplitExchanges D d t) : x = y.
Proof.
  destruct x as [x u], y as [y v].
  unshelve refine (= _; _).
  - apply functional_extensionality_dep. intro q. apply spropFunext. intro i.
    apply functional_extensionality_dep. intro a. apply functional_extensionality_dep. intro b.
    now exact ((mkPainting D.(1)%depscohs2.(_depsCohs).(_extraDeps) _).(UIP)).
  - apply functional_extensionality_dep. intro q. apply spropFunext. intro i.
    apply functional_extensionality_dep. intro r. apply spropFunext. intro j.
    apply functional_extensionality_dep. intro a. apply functional_extensionality_dep. intro b.
    now exact ((mkPainting D.(1)%depscohs2.(_depsCohs).(_extraDeps) _).(UIP)).
Qed.

Local Lemma stepRead {p k} {D : DepsCohs2 p.+1 k} (E : DepsCohs2Extension p.+1 k D)
  (x : ExtensionCell E) :
  matchingStep D (readCell E x) = readCell (D; E)%extradepscohs2 (regroup E x).
Proof.
  destruct x as [[d l] c]. refine (= eq_refl; _).
  refine (inverseOverProp (splitBoundary D d) (lawsUnique D d) _ _ _).
  now reflexivity.
Qed.

(** At [k = 0] only two faces remain. Their sole exchange compares
    them at zero, so the positive faces have no further exchanges. *)
Section Start.
Context {p} (D : DepsCohs2 p 0) (d : faceFrame (upperDeps D)).

Local Definition StartLayer := Layer (FaceAt (upperDeps D) d 0 leR_O).

Local Definition LastLayer (l : StartLayer) :=
  Layer (fun a => mkPainting (mkDepsCohs D).(_extraDeps)
    (mkRestrFrame (depsCohs := mkDepsCohs D) 0 leR_O a (d; l))).

Local Definition FirstTwoFaces :=
  {z : forall a, FaceAt (upperDeps D) d 0 leR_O a &T
    forall a, FaceAt (upperDeps D) d 1 (⇑ leR_O) a}.

Local Definition firstTwo : Faces (upperDeps D) d ≃ FirstTwoFaces :=
  splitFace (fun q i => forall a, FaceAt (upperDeps D) d q i a)
    ⨟ᵉ sigTEquivSnd (fun _ =>
      atZero (fun q i => forall a, FaceAt (upperDeps D) d q.+1 (⇑ i) a)).

Local Definition StartLaw (z : FirstTwoFaces) := forall a b,
  ExchangeAt D d (invEq firstTwo z) 0 leR_O 0 leR_O a b.

Local Definition startSplit : Boundary D d ≃ {z : FirstTwoFaces &T StartLaw z}.
Proof.
  refine (sigTEquiv firstTwo _). intro f.
  refine (atZero (fun q i => forall r j a b, ExchangeAt D d f q i r j a b) ⨟ᵉ _).
  now exact (atZero (fun r j => forall a b, ExchangeAt D d f 0 leR_O r j a b)).
Defined.

Local Definition SecondLayers := forall a,
  mkLayer (paintings := (mkDepsCohs D).(_deps).(_paintings))
    (mkDepsCohs D).(_deps).(_restrFrames)
    (mkRestrFrame (depsCohs := upperDeps D) 1 (⇑ leR_O) a d).

Local Definition StartEq (z : forall a, FaceAt (upperDeps D) d 0 leR_O a) (L : SecondLayers) :=
  forall a b, rew [mkPainting D.(_depsCohs).(_extraDeps)]
    (mkDepsCohs D).(_cohs).2 0 leR_O 0 leR_O a b d in
    mkRestrPainting D.(_extraDepsCohs) 0 leR_O a _ (z b) = nth (L a) b.

Local Definition SecondTails (L : SecondLayers) := forall a,
  mkPainting (mkDepsCohs D).(_extraDeps)
    (mkRestrFrame (depsCohs := upperDeps D) 1 (⇑ leR_O) a d; L a).

Local Definition initialLayers (l : StartLayer) : SecondLayers := fun a =>
  mkRestrLayer (mkDepsCohs D).(_restrPaintings) (mkDepsCohs D).(_cohs) 0 leR_O a d l.

Local Definition startOrder :
  {z : forall a, FaceAt (upperDeps D) d 0 leR_O a &T
    {u : {L : SecondLayers &T StartEq z L} &T SecondTails u.1}}
    ≃ {z : FirstTwoFaces &T StartLaw z} :=
  qinvEquiv (fun x => ((x.1; fun a => (x.2.1.1 a; x.2.2 a)); x.2.1.2))
    (fun y => (y.1.1; ((fun a => (y.1.2 a).1; y.2); fun a => (y.1.2 a).2)))
    (fun _ => eq_refl) (fun _ => eq_refl).

Local Definition startAt : {l : StartLayer &T LastLayer l} ≃ Boundary D d.
Proof.
  refine (_ ⨟ᵉ startOrder ⨟ᵉ startSplit⁻¹).
  refine (sigTEquiv (layerComponents _) _). intro l.
  unshelve refine (layerComponents _ ⨟ᵉ fiberAt (fun u => SecondTails u.1) _
    (initialLayers l; fun a b => eq_sym (nth_lmap _ l b))).
  unfold StartEq, SecondLayers.
  refine (sigContr (P := fun a v => forall b,
    rew [mkPainting D.(_depsCohs).(_extraDeps)]
      (mkDepsCohs D).(_cohs).2 0 leR_O 0 leR_O a b d in
    mkRestrPainting D.(_extraDepsCohs) 0 leR_O a _ (nth l b) = nth v b) _).
  intro a. now apply (pointFiber (layerComponents _)).
Defined.
End Start.

Definition TopFrame {p} (D : DepsCohs2 p 0) := mkFrame (mkDepsRestr (depsCohs := mkDepsCohs D)).

Local Definition initialMatching {p} (D : DepsCohs2 p 0) : TopFrame D ≃ MatchingData D :=
  splitBasePair (Z := LastLayer D) ⨟ᵉ sigTEquivSnd (startAt D).

Local Definition startCell {p} (D : DepsCohs2 p 0) (F : TopFrame D -> HSet) :
  {d & F d} ≃ ExtensionCell (TopCoh2Dep (depsCohs2 := D) F) :=
  qinvEquiv (fun x => (x.1.1.1; (x.1.1.2; (x.1.2; x.2))))
    (fun y => (((y.1; y.2.1); y.2.2.1); y.2.2.2)) (fun _ => eq_refl) (fun _ => eq_refl).

Local Lemma startRead {p} (D : DepsCohs2 p 0) (F : TopFrame D -> HSet) (x : {d & F d}) :
  initialMatching D x.1 = readCell (TopCoh2Dep F) (startCell D F x).
Proof.
  destruct x as [[[d l] m] c]. refine (= eq_refl; _).
  apply (eqvInj (startSplit D d)).
  refine (secEq (startSplit D d) _ • _). refine (= eq_refl; _).
  apply functional_extensionality_dep. intro a. apply functional_extensionality_dep. intro b.
  now exact ((mkPainting D.(_depsCohs).(_extraDeps) _).(UIP)).
Qed.

(** A descent records the projections from the top data [T] to
    the current data [D]. The constructor [here] makes no projection.
    Each [down] applies [proj1DepsCohs2], moving from [(p.+1, k)] to
    [(p, k.+1)]. One fewer layer remains in the partial frame and
    one more face position becomes explicit in the boundary.
    Recording both endpoints lets [carryExtension] move a filler
    along the same projections without transport along arithmetic
    identities. *)
Inductive Descent {n} (T : DepsCohs2 n 0) : forall {p k}, DepsCohs2 p k -> Type :=
| here : Descent T T
| down {p k} {D : DepsCohs2 p.+1 k} :
    Descent T D -> Descent T D.(1)%depscohs2.

Arguments here {n T}.
Arguments down {n T p k D} _.

(** Throughout the descent, the partial frame and its boundary
    together determine the original frame and conversely. The initial
    comparison exposes two face positions. Each [matchingStep]
    exposes another, until the partial frame is empty. *)
Fixpoint matchingEquiv {n} {T : DepsCohs2 n 0} {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  TopFrame T ≃ MatchingData D :=
  match c with
  | here => initialMatching T
  | down c => matchingEquiv c ⨟ᵉ matchingStep _
  end.

Section Along.
Context {n} {T : DepsCohs2 n 0} (F : TopFrame T -> HSet).

Fixpoint carryExtension {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  DepsCohs2Extension p k D :=
  match c with
  | here => TopCoh2Dep F
  | down c => (_; carryExtension c)%extradepscohs2
  end.

Fixpoint cellEquiv {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  {d & F d} ≃ ExtensionCell (carryExtension c) :=
  match c with
  | here => startCell T F
  | down c => cellEquiv c ⨟ᵉ regroup (carryExtension c)
  end.

(** Reading the faces of a cell commutes with moving its layers from
    the frame to the painting. The matching equivalence therefore gives
    the actual restrictions of the indexed tower. *)
Lemma cellBoundary {p k} {D : DepsCohs2 p k} (c : Descent T D) (x : {d & F d}) :
  matchingEquiv c x.1 = readCell (carryExtension c) (cellEquiv c x).
Proof.
  induction c.
  - now apply startRead.
  - now exact (f_equal (matchingStep D) IHc • stepRead (carryExtension c) (cellEquiv c x)).
Qed.

Definition raiseDescent {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  Descent (toDepsCohs2 (mkCohPaintings (TopCoh2Dep (depsCohs2 := T) F)))
    (toDepsCohs2 (mkCohPaintings (carryExtension c))).
Proof.
  induction c.
  - now exact here.
  - now exact (down IHc).
Defined.
End Along.

End FrameMatching.
