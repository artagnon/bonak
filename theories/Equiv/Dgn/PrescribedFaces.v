(** Faces of a prescribed degenerate frame. The distance in [faceDown]
    and the Above index both count from the top of the frame. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT HSet Funext Equiv.
From Bonak.Presheaf Require Import PresentationPrefixes.
From Bonak.νSet Require Import Layer νSet νDgnSet.
From Bonak.Equiv Require Import IndexedPresentation.
Import Logic.EqNotations.

Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Module Type νDgnSetSig (A : LayerSig).
Include νDgnSet.νDgnSet A.
End νDgnSetSig.

Module PrescribedFaces (A : LayerSig) (S : νDgnSetSig A).
Module Export DgnSet := S.
Module Export Sets := IndexedPresentation A DgnSet.νSet.
Import A DgnSet.νSet Sets.C.

Local Lemma faceDownStep {p k} (dc2: DepsCohs2 p.+1 k) fuel (ε: arity)
  (d: mkFrame (mkDepsRestr dc2.(_depsCohs))):
  faceDown dc2 fuel.+1 ε d =
  let y := faceDown dc2.(1)%depscohs2 fuel ε d.1 in
  ((y.1; y.2.1); y.2.2).
Proof.
  now reflexivity.
Qed.

Lemma faceDownAboveId {p k} (deps: DepsReflCohsSup p k)
  i (Hi: i <= p) (ε: arity)
  (d: mkFrame (RestrOfReflCohsSup deps))
  (c: mkPainting (RestrExtOfReflCohsSup deps) d):
  faceDown (Cohs2OfReflCohsSup deps) i ε (mkReflFrameAbove deps i Hi d c) =
  (d; c).
Proof.
  revert p k deps Hi d c; induction i; intros p k deps Hi d c.
  - unfold rawFace, mkReflFrameAbove, mkReflFramesAbove,
      mkReflFramesAboveOf0AndS, mkReflFrameAboveOf0AndS.
    cbn [projT2].
    unfold mkReflFrameAbove0, mkReflLayerAbove0.
    unfold lastFace. cbn [projT1 projT2].
    rewrite nth_lam.
    symmetry.
    now exact (eq_existT_curried
      (mkIdRestrReflFrameBelow deps.(_depsReflCohsInf) 0 leR_O ε d) eq_refl).
  - destruct p; [now destruct (leR_O_contra Hi) |].
    rewrite faceDownStep.
    change
      ((let y := faceDown (Cohs2OfReflCohsSup deps.(1)%depsreflcohssup) i ε
          (mkReflFrameAbove deps.(1)%depsreflcohssup i Hi d.1 (d.2; c)) in
        (((y.1; y.2.1); y.2.2):
          {d': mkFrame (RestrOfReflCohsSup deps) &T
            mkPainting (RestrExtOfReflCohsSup deps) d'})) = (d; c)).
    now rewrite IHi.
Qed.

Local Arguments mkDepsRestr {p k depsCohs}.

Local Definition mkReflCellAbove {p k} (deps: DepsReflCohsSup p k)
  (extra: DepsReflCohsSupExtension p k deps) i (Hi: i <= p)
  (d: mkFrame (RestrOfReflCohsSup deps))
  (c: mkPainting (RestrExtOfReflCohsSup deps) d):
  mkCell (mkDepsCohs (Cohs2OfReflCohsSup deps)) :=
  (mkReflFrameAbove deps i Hi d c; mkReflPaintingAbove deps extra i Hi d c).

Local Lemma mkReflCellAboveStep {p k} (deps: DepsReflCohsSup p.+1 k)
  (extra: DepsReflCohsSupExtension p.+1 k deps) i (Hi: i <= p)
  (d: mkFrame (RestrOfReflCohsSup deps))
  (c: mkPainting (RestrExtOfReflCohsSup deps) d):
  mkReflCellAbove deps extra i.+1 (⇑ Hi) d c =
  let y := mkReflCellAbove deps.(1)%depsreflcohssup (deps; extra)%extradepsreflcohssup
    i Hi d.1 (d.2; c) in
  ((y.1; y.2.1); y.2.2).
Proof.
  now reflexivity.
Qed.

Local Lemma faceDownAboveSup {p k} (deps: DepsReflCohs2 p k)
  q i (Hq: q <= i) (Hi: i <= p) (ε: arity)
  (d: mkFrame (RestrOfReflCohsSup (mkDepsReflCohsSup deps)))
  (c: mkPainting (RestrExtOfReflCohsSup (mkDepsReflCohsSup deps)) d):
  faceDown (Cohs2OfReflCohsSup (mkDepsReflCohsSup deps)) q ε
    (mkReflFrameAbove (mkDepsReflCohsSup deps) i.+1 (⇑ Hi) d c) =
  let y := faceDown (Cohs2OfReflCohsSup deps.(_depsReflCohsSup)) q ε d in
  mkReflCellAbove deps.(_depsReflCohsSup) deps.(_extraDepsReflCohsSup) i Hi y.1 y.2.
Proof.
  revert p k deps i Hq Hi d c; induction q; intros p k deps i Hq Hi d c.
  - unfold rawFace, mkReflCellAbove.
    unfold lastFace. cbn [projT1 projT2].
    unfold mkReflFrameAbove, mkReflFramesAbove, mkReflFramesAboveOf0AndS,
      mkReflFrameAboveOf0AndS.
    cbn [projT2].
    unfold mkReflFramesAboveS.
    cbn [mkCohReflRestrFrameAboveSupTypesAndReflFramesAbove
      ReflFramesAboveSDef mkReflLayerAbove projT1 projT2].
    rewrite nth_lam.
    symmetry.
    now exact (eq_existT_curried
      ((mkCohReflRestrFramesAboveSup deps).2 i 0 Hi leR_O ε d.1 (d.2; c))
      eq_refl).
  - destruct i; [now destruct (leR_O_contra Hq) |].
    destruct p; [now destruct (leR_O_contra Hi) |].
    rewrite 2 faceDownStep.
    cbv zeta.
    rewrite (mkReflCellAboveStep deps.(_depsReflCohsSup)
      deps.(_extraDepsReflCohsSup) i (⇓ Hi)).
    now exact (f_equal
      (fun y:
        {d': mkFrame (RestrOfReflCohsSup (mkDepsReflCohsSup deps.(1)%depsreflcohs2)) &T
          mkPainting (RestrExtOfReflCohsSup (mkDepsReflCohsSup deps.(1)%depsreflcohs2)) d'} =>
        (((y.1; y.2.1); y.2.2):
          {d': mkFrame (RestrOfReflCohsSup (mkDepsReflCohsSup deps)) &T
            mkPainting (RestrExtOfReflCohsSup (mkDepsReflCohsSup deps)) d'}))
      (IHq _ _ deps.(1)%depsreflcohs2 i Hq Hi d.1 (d.2; c))).
Qed.

Local Definition mkReflCellBelow {p k} (deps: DepsReflCohsSup p k)
  (extra: DepsReflCohsSupExtension p k deps) i (Hi: i <= k)
  (d: mkFrame (RestrOfReflCohsSup deps))
  (c: mkPainting (RestrExtOfReflCohsSup deps) d):
  mkCell (upperDeps (Cohs2OfReflCohsSup deps)) :=
  (mkReflFrameBelow deps.(_depsReflCohsInf) i Hi d;
   mkReflPaintingBelow deps extra i Hi d c).

Local Lemma mkReflCellBelowStep {p k} (deps: DepsReflCohsSup p.+1 k)
  (extra: DepsReflCohsSupExtension p.+1 k deps) i (Hi: i <= k)
  (d: mkFrame (RestrOfReflCohsSup deps))
  (c: mkPainting (RestrExtOfReflCohsSup deps) d):
  mkReflCellBelow deps extra i Hi d c =
  let y := mkReflCellBelow deps.(1)%depsreflcohssup (deps; extra)%extradepsreflcohssup
    i.+1 (⇑ Hi) d.1 (d.2; c) in
  ((y.1; y.2.1); y.2.2).
Proof.
  now reflexivity.
Qed.

Local Lemma faceDownBelowInf {p k} (deps: DepsReflCohs2 p k)
  q (Hq: q <= p) i (Hi: i <= k) (ε: arity)
  (d: mkFrame (RestrOfReflCohsSup (mkDepsReflCohsSup deps))):
  faceDown (Cohs2OfReflCohsSup (mkDepsReflCohsSup deps)).(1) q ε
    (mkReflFrameBelow (mkDepsReflCohsSup deps).(_depsReflCohsInf) i Hi d) =
  let y := faceDown (Cohs2OfReflCohsSup deps.(_depsReflCohsSup)) q ε d in
  mkReflCellBelow deps.(_depsReflCohsSup) deps.(_extraDepsReflCohsSup) i Hi y.1 y.2.
Proof.
  revert p k deps Hq i Hi d; induction q; intros p k deps Hq i Hi d.
  - unfold rawFace, mkReflCellBelow.
    unfold lastFace. cbn [projT1 projT2].
    unfold mkReflFrameBelow, mkReflFramesBelow.
    cbn [mkCohReflRestrFrameBelowInfTypesAndReflFramesBelow
      ReflFramesBelowDef mkReflLayerBelow projT1 projT2].
    rewrite nth_lmap.
    symmetry.
    now exact (eq_existT_curried
      ((mkCohReflRestrFramesBelowInf deps).2 i 0 Hi leR_O ε d.1)
      eq_refl).
  - destruct p; [now destruct (leR_O_contra Hq) |].
    rewrite 2 faceDownStep. cbv zeta.
    rewrite (mkReflCellBelowStep deps.(_depsReflCohsSup)
      deps.(_extraDepsReflCohsSup) i Hi).
    now exact (f_equal
      (fun y:
        {d': mkFrame (mkDepsRestr (depsCohs :=
          CohsOfReflCohsSup deps.(_depsReflCohsSup).(1)%depsreflcohssup)).(1) &T
          mkPainting (AddRestrDep _ (mkExtraDeps (CohsExtOfReflCohsSup
            deps.(_depsReflCohsSup).(1)%depsreflcohssup))) d'} =>
        (((y.1; y.2.1); y.2.2):
          {d': mkFrame (mkDepsRestr (depsCohs :=
            CohsOfReflCohsSup deps.(_depsReflCohsSup))).(1) &T
            mkPainting (AddRestrDep _ (mkExtraDeps (CohsExtOfReflCohsSup
              deps.(_depsReflCohsSup)))) d'}))
      (IHq _ _ deps.(1)%depsreflcohs2 Hq i.+1 (⇑ Hi) d.1)).
Qed.

Local Lemma faceDownAboveInf {p k} (deps: DepsReflCohs2 p k)
  q i (Hi: i <= q) (Hq: q <= p) (ε: arity)
  (d: mkFrame (RestrOfReflCohsSup (mkDepsReflCohsSup deps)))
  (c: mkPainting (RestrExtOfReflCohsSup (mkDepsReflCohsSup deps)) d):
  faceDown (Cohs2OfReflCohsSup (mkDepsReflCohsSup deps)) q.+1 ε
    (mkReflFrameAbove (mkDepsReflCohsSup deps) i (Hi ↕ (↑ Hq)) d c) =
  let y := faceDown (Cohs2OfReflCohsSup deps.(_depsReflCohsSup)) q ε d in
  mkReflCellAbove deps.(_depsReflCohsSup) deps.(_extraDepsReflCohsSup)
    i (Hi ↕ Hq) y.1 y.2.
Proof.
  revert p k deps q Hi Hq d c; induction i; intros p k deps q Hi Hq d c.
  - rewrite faceDownStep.
    now exact (f_equal
      (fun y:
        {d': mkFrame (mkDepsRestr (depsCohs :=
          CohsOfReflCohsSup deps.(_depsReflCohsSup))).(1) &T
          mkPainting (AddRestrDep _ (mkExtraDeps (CohsExtOfReflCohsSup
            deps.(_depsReflCohsSup)))) d'} =>
        (((y.1; y.2.1); y.2.2):
          {d': mkFrame (RestrOfReflCohsSup (mkDepsReflCohsSup deps)) &T
            mkPainting (RestrExtOfReflCohsSup (mkDepsReflCohsSup deps)) d'}))
      (faceDownBelowInf deps q Hq 0 leR_O ε d)).
  - destruct q; [now destruct (leR_O_contra Hi) |].
    destruct p; [now destruct (leR_O_contra Hq) |].
    rewrite faceDownStep.
    rewrite (faceDownStep (Cohs2OfReflCohsSup deps.(_depsReflCohsSup)) q ε d).
    cbv zeta.
    rewrite (mkReflCellAboveStep deps.(_depsReflCohsSup)
      deps.(_extraDepsReflCohsSup) i (Hi ↕ Hq)).
    now exact (f_equal
      (fun y:
        {d': mkFrame (RestrOfReflCohsSup (mkDepsReflCohsSup deps.(1)%depsreflcohs2)) &T
          mkPainting (RestrExtOfReflCohsSup (mkDepsReflCohsSup deps.(1)%depsreflcohs2)) d'} =>
        (((y.1; y.2.1); y.2.2):
          {d': mkFrame (RestrOfReflCohsSup (mkDepsReflCohsSup deps)) &T
            mkPainting (RestrExtOfReflCohsSup (mkDepsReflCohsSup deps)) d'}))
      (IHi _ _ deps.(1)%depsreflcohs2 q Hi Hq d.1 (d.2; c))).
Qed.

(** For a fixed frame path, equality of total cells identifies the fillers. *)
Lemma totalSndEq {B : HSet} {P : B -> Type} {x y : B} {u : P x} {v : P y}
  (e : x = y) (h : ((x; u) : {b : B &T P b}) = (y; v)) :
  rew [P] e in u = v.
Proof.
  pose proof (projT2_eq h) as H.
  now rewrite (B.(UIP) (h := projT1_eq h) (g := e)) in H.
Qed.

(** The matching equivalence detects equality of frames by their faces.
    With a single face, this is layer extensionality. *)
Lemma sameFrame n (X : Prefix n.+2) (x y : frame n.+1 X.1)
  (h : forall i, i <= n -> forall a,
    faceDown (top n X) (n - i) a x = faceDown (top n X) (n - i) a y) : x = y.
Proof.
  destruct n as [|n].
  - destruct x as [[] l], y as [[] m].
    refine (= eq_refl; _). apply ext. intro a.
    now exact (totalSndEq (B := frame 0 X.1.1) (P := fun z => Dom (X.1.2 z))
      eq_refl (h 0 leR_O a)).
  - apply (eqvInj (boundary n X.1)). unshelve refine (= _; _).
    + apply functional_extensionality_dep. intro i. apply spropFunext. intro j.
      apply functional_extensionality_dep. intro a.
      rewrite (boundaryFace n X.1 (fun _ => hunit) (x; tt) i j a),
        (boundaryFace n X.1 (fun _ => hunit) (y; tt) i j a).
      now exact (h i j a).
    + now apply compatibleUnique.
Qed.

Definition History n (X : Prefix n) := (νDgnSetAt n).(dgnPrefix) X.

Definition stepData n (X : Prefix n.+1) (R : History n.+1 X) :=
  (νDgnSetAt n).(dgnStepData) X.1 R.1 X.2 R.2.

Definition aboveDeps n (X : Prefix n.+2) (R : History n.+1 X.1) :=
  dgnDepsReflCohsSupFromData _ _ X.2 (stepData n X.1 R).

Definition coherenceDeps n (X : Prefix n.+3) (R : History n.+2 X.1) :=
  dgnDepsReflCohs2FromData _ _ _ X.2 (stepData n X.1.1 R.1) R.2.1 R.2.2.

Definition Fillers n (X : Prefix n.+2) (R : History n.+1 X.1) :=
  dgnHasReflFromData _ _ X.2 (stepData n X.1 R).

Definition Coherent n (X : Prefix n.+2) (R : History n.+1 X.1) (L : Fillers n X R) :=
  dgnCohLFromData _ _ X.2 (stepData n X.1 R) L.

Definition LayerData n (X : Prefix n.+2) (R : History n.+1 X.1) :=
  (νDgnSetAt n.+1).(dgnStepType) X.1 R X.2.

(** The indexed operation takes its distance from the last position,
    while the presentation numbers positions from zero. *)
Definition prescribedFrame n (X : Prefix n.+2) (R : History n.+1 X.1)
  i (j : i <= n) (x : cells n X.1) : frame n.+1 X.1 :=
  mkReflFrameAbove (aboveDeps n X R) (n - i) (sub_leR n i) x.1 x.2.

Definition insert n (X : Prefix n.+2) (R : History n.+1 X.1) (L : Fillers n X R) :
  DgnMaps n (cells n X.1) (cells n.+1 X) :=
  fun i j x => (prescribedFrame n X R i j x; L (n - i) (sub_leR n i) x.1 x.2).

Definition last n (X : Prefix n.+2) (R : History n.+2 X) :=
  insert n X R.1 R.2.1.

Lemma insertId n (X : Prefix n.+2) (R : History n.+1 X.1) (L : Fillers n X R) :
  Identity arity n (faces n X) (insert n X R L).
Proof.
  intros q i a x.
  now exact (faceDownAboveId (aboveDeps n X R) (n - q) (sub_leR n q) a x.1 x.2).
Qed.

Lemma prescribedBelow n (X : Prefix n.+3) (R : History n.+2 X.1)
  r q (j : r <= q) (i : q <= n) a (x : cells n.+1 X.1) :
  faceDown (top n.+1 X) (n.+1 - r) a (prescribedFrame n.+1 X R q.+1 (⇑ i) x) =
  last n X.1 R q i (faces n X.1 r (j ↕ i) a x).
Proof.
  unfold faces. rewrite (subSuccL (j ↕ i)).
  now exact (faceDownAboveInf (coherenceDeps n X R) (n - r) (n - q)
    (subAntitone j) (sub_leR n r) a x.1 x.2).
Qed.

Lemma prescribedAbove n (X : Prefix n.+3) (R : History n.+2 X.1)
  q (i : q <= n) r (j : r <= q) a (x : cells n.+1 X.1) :
  faceDown (top n.+1 X) (n.+1 - q.+1) a (prescribedFrame n.+1 X R r (j ↕ ↑ i) x) =
  last n X.1 R r (j ↕ i) (faces n X.1 q i a x).
Proof.
  unfold prescribedFrame. generalize (sub_leR n.+1 r).
  rewrite (subSuccL (j ↕ i)). intro h.
  now exact (faceDownAboveSup (coherenceDeps n X R) (n - q) (n - r)
    (subAntitone j) (sub_leR n r) a x.1 x.2).
Qed.

Lemma insertTwice n (X : Prefix n.+3) (R : History n.+2 X.1)
  (u : LayerData n.+1 X R) r q (j : r <= q) (i : q <= n) x :
  insert n.+1 X R u.1 r (j ↕ ↑ i) (last n X.1 R q i x) =
  insert n.+1 X R u.1 q.+1 (⇑ i) (last n X.1 R r (j ↕ i) x).
Proof.
  unfold insert, prescribedFrame. generalize (sub_leR n.+1 r).
  rewrite (subSuccL (j ↕ i)). intro h.
  refine (= ((stepData n.+1 X.1 R).(dgnDataCore).(cohReflAboveAboveFrames) X.2).2
    (n - q) (n - r) (subAntitone j) (sub_leR n r) x.1 x.2; _).
  now exact (u.2.2 (n - q) (n - r) (subAntitone j) (sub_leR n r) x.1 x.2).
Qed.

End PrescribedFaces.
