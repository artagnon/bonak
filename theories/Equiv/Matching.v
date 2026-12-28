(** The matching object of an indexed frame. A boundary records the
    remaining faces and the equations between their restrictions. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT Equiv Funext HSet Contractible.
From Bonak.Equiv Require Import Split.
From Bonak.νSet Require Import Layer νSet.
Import Logic.EqNotations.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Module Matching (A : LayerSig) (Core : νSetSig A).
Import A Core.

Definition components (B : arity -> HSet) : Layer B ≃ (forall a, B a).
Proof.
  refine (qinvEquiv nth lam _ _).
  - intro l. apply ext. now apply nth_lam.
  - intro f. apply functional_extensionality_dep. now apply nth_lam.
Defined.

Definition next {p k} (D : DepsCohs p k) := mkDepsRestr (depsCohs := D).
Definition up {p k} (D : DepsCohs2 p k) := proj1DepsCohs (mkDepsCohs D).
Definition Base {p k} (D : DepsCohs p k) := mkFrame (proj1DepsRestr (next D)).
Definition FaceAt {p k} (D : DepsCohs p k) (d : Base D) q (i : q <= k) a :=
  mkPainting D.(_extraDeps) (mkRestrFrame (depsCohs := D) q i a d).
Definition Faces {p k} (D : DepsCohs p k) (d : Base D) :=
  forall q i a, FaceAt D d q i a.

Definition EqAt {p k} (D : DepsCohs2 p k) (d : Base (up D))
  (f : Faces (up D) d) q (i : q <= k) r (j : r <= q) (a b : arity) :=
  rew [mkPainting D.(_depsCohs).(_extraDeps)]
    (mkDepsCohs D).(_cohs).2 q i r j a b d in
    mkRestrPainting D.(_extraDepsCohs) q i a _ (f r (j ↕ ↑ i) b) =
    mkRestrPainting D.(_extraDepsCohs) r (j ↕ i) b _ (f (S q) (⇑ i) a).
Definition Swaps {p k} (D : DepsCohs2 p k) d (f : Faces (up D) d) :=
  forall q i r j a b, EqAt D d f q i r j a b.
Definition Boundary {p k} (D : DepsCohs2 p k) d := {f : Faces (up D) d &T Swaps D d f}.
Definition Result {p k} (D : DepsCohs2 p k) := {d : Base (up D) &T Boundary D d}.

(** Splitting off face zero leaves a layer and a tail in each positive
    face. The exchanges with face zero prescribe every component of
    these layers. [uniqueLayers] contracts the layers together with
    those exchange paths. *)
Section Unroll.
Context {p k} (D : DepsCohs2 (S p) k).
Let C := proj1DepsCohs2 D.
Context (d : Base (up C)).
Definition First := Layer (FaceAt (up C) d 0 leR_O).
Definition Layers := forall q (i : q <= S k) a,
  mkLayer (paintings := (up D).(_deps).(_paintings)) (up D).(_deps).(_restrFrames)
    (mkRestrFrame (depsCohs := up C) (S q) (⇑ i) a d).
Definition Tails (L : Layers) := forall q (i : q <= S k) a,
  mkPainting (up D).(_extraDeps)
    (mkRestrFrame (depsCohs := up C) (S q) (⇑ i) a d; L q i a).

Definition Zero := forall a, FaceAt (up C) d 0 leR_O a.
Definition Parts := {z : Zero &T {L : Layers &T Tails L}}.
Definition separate : Faces (up C) d ≃ Parts.
Proof.
  refine (splitFace (fun q i => forall a, FaceAt (up C) d q i a) ⨟ᵉ _).
  apply sigTEquivSnd. intro z.
  now exact (qinvEquiv (fun f => (fun q i a => (f q i a).1; fun q i a => (f q i a).2))
    (fun t q i a => (t.1 q i a; t.2 q i a)) (fun _ => eq_refl) (fun _ => eq_refl)).
Defined.

Definition LayerLaw (z : Zero) q (i : q <= S k) a
  (v : mkLayer (paintings := (up D).(_deps).(_paintings)) (up D).(_deps).(_restrFrames)
    (mkRestrFrame (depsCohs := up C) (S q) (⇑ i) a d)) := forall b,
  rew [mkPainting C.(_depsCohs).(_extraDeps)]
    (mkDepsCohs C).(_cohs).2 q i 0 leR_O a b d in
    mkRestrPainting C.(_extraDepsCohs) q i a _ (z b) = nth v b.
Definition ZeroEq (z : Zero) (L : Layers) := forall q i a, LayerLaw z q i a (L q i a).
Definition PosEq (t : Parts) := forall q (i : q <= k) r (j : r <= q) a b,
  EqAt C d (invEq separate t) (S q) (⇑ i) (S r) (⇑ j) a b.
Definition Laws (t : Parts) := {_: ZeroEq t.1 t.2.1 &T PosEq t}.
Definition splitBoundary : Boundary C d ≃ {t : Parts &T Laws t}.
Proof.
  refine (sigTEquiv separate _). intro f.
  now exact (splitExchange (fun q i r j => forall a b, EqAt C d f q i r j a b)).
Defined.

Definition forced (l : First) : Layers := fun q i a =>
  mkRestrLayer (up D).(_restrPaintings) (up D).(_cohs) q i a d l.

Definition zeroPath (l : First) : ZeroEq (nth l) (forced l) :=
  fun q i a b => eq_sym (nth_lmap _ l b).

Lemma uniqueLayers (z : Zero) : Contr {L : Layers &T ZeroEq z L}.
Proof.
  refine (sigContr (P := fun q l => forall i a, LayerLaw z q i a (l i a)) _). intro q.
  refine (sSigContr (P := fun i l => forall a, LayerLaw z q i a (l a)) _). intro i.
  refine (sigContr (P := LayerLaw z q i) _). intro a.
  now apply (pointFiber (components _)).
Qed.

Definition positive (l : First) (f : Faces (up D) (d; l)) :
  Swaps D (d; l) f ≃ PosEq (nth l; (forced l; f)).
Proof.
  unfold Swaps, PosEq.
  apply piEquiv. intro q. apply sPiEquiv. intro i.
  apply piEquiv. intro r. apply sPiEquiv. intro j.
  apply piEquiv. intro a. apply piEquiv. intro b.
  now exact (pathOverSet
    (P := mkLayer (paintings := D.(_depsCohs).(_deps).(_paintings))
      D.(_depsCohs).(_deps).(_restrFrames))
    (mkPainting D.(_depsCohs).(_extraDeps))
    ((mkDepsCohs C).(_cohs).2 (S q) (⇑ i) (S r) (⇑ j) a b d)
    (mkCohLayer D.(_cohPaintings) (prevCohFrames := (mkDepsCohs C).(_cohs))
      q (Hq := i) r (Hr := j) a b d l)
    (mkRestrPainting D.(_extraDepsCohs) q i a _ (f r (j ↕ ↑ i) b))
    (mkRestrPainting D.(_extraDepsCohs) r (j ↕ i) b _ (f (S q) (⇑ i) a))).
Defined.

Definition Rest (z : Zero) (u : {L : Layers &T ZeroEq z L}) :=
  {f : Tails u.1 &T PosEq (z; (u.1; f))}.

Definition ordered : {z : Zero &T {u : {L : Layers &T ZeroEq z L} &T Rest z u}}
    ≃ {t : Parts &T Laws t} :=
  qinvEquiv (fun x => ((x.1; (x.2.1.1; x.2.2.1)); (x.2.1.2; x.2.2.2)))
    (fun y => (y.1.1; ((y.1.2.1; y.2.1); (y.1.2.2; y.2.2))))
    (fun _ => eq_refl) (fun _ => eq_refl).

Definition unroll : {l : First &T Boundary D (d; l)} ≃ {t : Parts &T Laws t}.
Proof.
  refine (_ ⨟ᵉ ordered). refine (sigTEquiv (components _) _). intro l.
  refine (_ ⨟ᵉ fiberAt (Rest (nth l)) (uniqueLayers (nth l)) (forced l; zeroPath l)).
  now exact (sigTEquivSnd (positive l)).
Defined.
End Unroll.

Definition step {p k} (D : DepsCohs2 (S p) k) :
  Result D ≃ Result (proj1DepsCohs2 D).
Proof.
  refine ((assoc (Z := fun d l => Boundary D (d; l)))⁻¹ ⨟ᵉ _).
  now exact (sigTEquivSnd (fun d => unroll D d ⨟ᵉ (splitBoundary D d)⁻¹)).
Defined.

Definition grow {p k} {D : DepsCohs2 p k} (E : DepsCohs2Extension p k D) :=
  proj1DepsCohs2 (toDepsCohs2 (mkCohPaintings E)).
Definition Cell {p k} {D : DepsCohs2 p k} (E : DepsCohs2Extension p k D) :=
  hsigT (A := Base (up D)) (mkPainting (up (grow E)).(_extraDeps)).
Definition readCell {p k} {D : DepsCohs2 p k} (E : DepsCohs2Extension p k D)
  (x : Cell E) : Result D :=
  (x.1; (fun q i a => mkRestrPainting (grow E).(_extraDepsCohs) q i a x.1 x.2;
         fun q i r j a b => mkCohPainting E q i r j a b x.1 x.2)).

Definition regroup {p k} {D : DepsCohs2 (S p) k} (E : DepsCohs2Extension (S p) k D) :
  Cell E ≃ Cell (AddCoh2Dep D E) :=
  qinvEquiv (fun x => (x.1.1; (x.1.2; x.2))) (fun x => ((x.1; x.2.1); x.2.2))
    (fun _ => eq_refl) (fun _ => eq_refl).

Lemma lawsUnique {p k} (D : DepsCohs2 (S p) k) d t (x y : Laws D d t) : x = y.
Proof.
  destruct x as [x u], y as [y v].
  unshelve refine (= _; _).
  - apply functional_extensionality_dep. intro q. apply spropFunext. intro i.
    apply functional_extensionality_dep. intro a. apply functional_extensionality_dep. intro b.
    now exact ((mkPainting (proj1DepsCohs2 D).(_depsCohs).(_extraDeps) _).(UIP)).
  - apply functional_extensionality_dep. intro q. apply spropFunext. intro i.
    apply functional_extensionality_dep. intro r. apply spropFunext. intro j.
    apply functional_extensionality_dep. intro a. apply functional_extensionality_dep. intro b.
    now exact ((mkPainting (proj1DepsCohs2 D).(_depsCohs).(_extraDeps) _).(UIP)).
Qed.

Lemma stepRead {p k} {D : DepsCohs2 (S p) k} (E : DepsCohs2Extension (S p) k D)
  (x : Cell E) : step D (readCell E x) = readCell (AddCoh2Dep D E) (regroup E x).
Proof.
  destruct x as [[d l] c]. refine (= eq_refl; _).
  refine (inverseOverProp (splitBoundary D d) (lawsUnique D d) _ _ _).
  now reflexivity.
Qed.

(** At [k = 0] only two faces remain. Their sole exchange compares
    them at zero, so the positive faces have no further exchanges. *)
Section Start.
Context {p} (D : DepsCohs2 p 0) (d : Base (up D)).
Definition StartLayer := Layer (FaceAt (up D) d 0 leR_O).
Definition LastLayer (l : StartLayer) :=
  Layer (fun a => mkPainting (mkDepsCohs D).(_extraDeps)
    (mkRestrFrame (depsCohs := mkDepsCohs D) 0 leR_O a (d; l))).

Definition startParts :=
  {z : forall a, FaceAt (up D) d 0 leR_O a &T
    forall a, FaceAt (up D) d 1 (⇑ leR_O) a}.
Definition firstTwo : Faces (up D) d ≃ startParts :=
  splitFace (fun q i => forall a, FaceAt (up D) d q i a)
    ⨟ᵉ sigTEquivSnd (fun _ => atZero (fun q i => forall a, FaceAt (up D) d (S q) (⇑ i) a)).

Definition StartLaw (z : startParts) := forall a b,
  EqAt D d (invEq firstTwo z) 0 leR_O 0 leR_O a b.
Definition startSplit : Boundary D d ≃ {z : startParts &T StartLaw z}.
Proof.
  refine (sigTEquiv firstTwo _). intro f.
  refine (atZero (fun q i => forall r j a b, EqAt D d f q i r j a b) ⨟ᵉ _).
  now exact (atZero (fun r j => forall a b, EqAt D d f 0 leR_O r j a b)).
Defined.

Definition Heads := forall a,
  mkLayer (paintings := (mkDepsCohs D).(_deps).(_paintings))
    (mkDepsCohs D).(_deps).(_restrFrames)
    (mkRestrFrame (depsCohs := up D) 1 (⇑ leR_O) a d).
Definition StartEq (z : forall a, FaceAt (up D) d 0 leR_O a) (L : Heads) :=
  forall a b, rew [mkPainting D.(_depsCohs).(_extraDeps)]
    (mkDepsCohs D).(_cohs).2 0 leR_O 0 leR_O a b d in
    mkRestrPainting D.(_extraDepsCohs) 0 leR_O a _ (z b) = nth (L a) b.
Definition Last (L : Heads) := forall a,
  mkPainting (mkDepsCohs D).(_extraDeps)
    (mkRestrFrame (depsCohs := up D) 1 (⇑ leR_O) a d; L a).
Definition initial (l : StartLayer) : Heads := fun a =>
  mkRestrLayer (mkDepsCohs D).(_restrPaintings) (mkDepsCohs D).(_cohs) 0 leR_O a d l.

Definition startOrder :
  {z : forall a, FaceAt (up D) d 0 leR_O a &T
    {u : {L : Heads &T StartEq z L} &T Last u.1}} ≃ {z : startParts &T StartLaw z} :=
  qinvEquiv (fun x => ((x.1; fun a => (x.2.1.1 a; x.2.2 a)); x.2.1.2))
    (fun y => (y.1.1; ((fun a => (y.1.2 a).1; y.2); fun a => (y.1.2 a).2)))
    (fun _ => eq_refl) (fun _ => eq_refl).

Definition startAt : {l : StartLayer &T LastLayer l} ≃ Boundary D d.
Proof.
  refine (_ ⨟ᵉ startSplit⁻¹).
  refine (_ ⨟ᵉ startOrder). refine (sigTEquiv (components _) _). intro l.
  unshelve refine (components _ ⨟ᵉ fiberAt (fun u => Last u.1) _
    (initial l; fun a b => eq_sym (nth_lmap _ l b))).
  unfold StartEq, Heads.
  refine (sigContr (P := fun a v => forall b,
    rew [mkPainting D.(_depsCohs).(_extraDeps)]
      (mkDepsCohs D).(_cohs).2 0 leR_O 0 leR_O a b d in
    mkRestrPainting D.(_extraDepsCohs) 0 leR_O a _ (nth l b) = nth v b) _).
  intro a. now apply (pointFiber (components _)).
Defined.
End Start.

Definition Frame {p} (D : DepsCohs2 p 0) := mkFrame (next (mkDepsCohs D)).
Definition start {p} (D : DepsCohs2 p 0) : Frame D ≃ Result D :=
  (assoc (Z := LastLayer D))⁻¹ ⨟ᵉ sigTEquivSnd (startAt D).

Definition startCell {p} (D : DepsCohs2 p 0) (F : Frame D -> HSet) :
  hsigT F ≃ Cell (TopCoh2Dep (depsCohs2 := D) F) :=
  qinvEquiv (fun x => (x.1.1.1; (x.1.1.2; (x.1.2; x.2))))
    (fun y => (((y.1; y.2.1); y.2.2.1); y.2.2.2)) (fun _ => eq_refl) (fun _ => eq_refl).

Lemma startRead {p} (D : DepsCohs2 p 0) (F : Frame D -> HSet) (x : hsigT F) :
  start D x.1 = readCell (TopCoh2Dep F) (startCell D F x).
Proof.
  destruct x as [[[d l] m] c]. refine (= eq_refl; _).
  apply (eqvInj (startSplit D d)).
  refine (secEq (startSplit D d) _ • _). refine (= eq_refl; _).
  apply functional_extensionality_dep. intro a. apply functional_extensionality_dep. intro b.
  now exact ((mkPainting D.(_depsCohs).(_extraDeps) _).(UIP)).
Qed.

(** Each projection reduces [p] and increases [k]. Indexing a descent
    by both endpoints lets [carry] move a filler along the same projections
    without transporting along arithmetic identities. *)
Inductive Descent {n} (T : DepsCohs2 n 0) : forall {p k}, DepsCohs2 p k -> Type :=
| here : Descent T T
| down {p k} {D : DepsCohs2 (S p) k} :
    Descent T D -> Descent T (proj1DepsCohs2 D).

Arguments here {n T}.
Arguments down {n T p k D} _.

Section Along.
Context {n} {T : DepsCohs2 n 0} (F : Frame T -> HSet).
Fixpoint carry {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  DepsCohs2Extension p k D :=
  match c with
  | here => TopCoh2Dep F
  | down c => AddCoh2Dep _ (carry c)
  end.

Fixpoint matching {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  Frame T ≃ Result D :=
  match c with
  | here => start T
  | down c => matching c ⨟ᵉ step _
  end.

Fixpoint flatten {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  hsigT F ≃ Cell (carry c) :=
  match c with
  | here => startCell T F
  | down c => flatten c ⨟ᵉ regroup (carry c)
  end.

(** Reading the faces of a cell commutes with moving its layers from
    the frame to the painting. The matching equivalence therefore gives
    the actual restrictions of the indexed tower. *)
Lemma readFlatten {p k} {D : DepsCohs2 p k} (c : Descent T D) (x : hsigT F) :
  matching c x.1 = readCell (carry c) (flatten c x).
Proof.
  induction c.
  - now apply startRead.
  - now exact (f_equal (step D) IHc • stepRead (carry c) (flatten c x)).
Qed.

Definition raise {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  Descent (toDepsCohs2 (mkCohPaintings (TopCoh2Dep (depsCohs2 := T) F)))
    (toDepsCohs2 (mkCohPaintings (carry c))).
Proof.
  induction c.
  - now exact here.
  - now exact (down IHc).
Defined.
End Along.

End Matching.
