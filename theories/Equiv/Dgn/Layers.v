(** The local comparison of degeneracy layers. The three face laws
    determine the frame of a degenerate cell. The remaining choice is a
    filler, and the equation between two insertions identifies the two
    resulting fillers over the prescribed frame path. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT HSet Funext Equiv.
From Bonak.νSet Require Import Layer νSet νDgnSet.
From Bonak.Equiv.Dgn Require Import Window Boundary.
Import Logic.EqNotations.

Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Module Layers (A : LayerSig) (S : νDgnSetSig A).
Module Export B := Boundary.Boundary A S.
Import A B.DgnSet B.DgnSet.νSet B.Sets B.Sets.C.

Definition newMap n (X : Prefix n.+1) (R : History n.+1 X) :
  DegSlot arity n (table n.+1 X).
Proof.
  destruct n as [|n].
  - now exact tt.
  - now exact (last n X R).
Defined.

Fixpoint operations n : forall (X : Prefix n), History n X -> DegRow arity n (table n X).
Proof.
  destruct n as [|n]; intros X R.
  - now exact tt.
  - now exact (operations n X.1 R.1; newMap n X R).
Defined.

Local Abbreviation Map n X := (Deg n (cells n X.1) (cells n.+1 X)).

Definition Rule n (X : Prefix n.+2) (R : History n.+1 X.1)
  (d : Map n X) :=
  LawSlot arity n.+1 (table n.+2 X; (operations n.+1 X.1 R; d)).

Definition legal n (X : Prefix n.+2) (R : History n.+1 X.1)
  (u : LayerData n X R) : Rule n X R (insert n X R u.1).
Proof.
  destruct n as [|n].
  - now exact (insertId 0 X R u.1).
  - now exact (insertId n.+1 X R u.1;
      {| below := prescribedBelow n X R; above := prescribedAbove n X R;
         twice := insertTwice n X R u |}).
Defined.

Lemma ruleId n (X : Prefix n.+2) (R : History n.+1 X.1)
  (d : Map n X) (h : Rule n X R d) : Identity arity n (faces n X) d.
Proof.
  destruct n as [|n].
  - now exact h.
  - now exact h.1.
Qed.

(** A face lies below, at or above the inserted position. The
    corresponding law identifies it with the face of the frame computed
    by [mkReflFrameAbove]. *)
Lemma prescribedEq n (X : Prefix n.+2) (R : History n.+1 X.1)
  (d : Map n X) (h : Rule n X R d) i (j : i <= n) (x : cells n X.1) :
  (d i j x).1 = prescribed n X R i j x.
Proof.
  apply (sameFrame n X). intros r l a. destruct (natOrder r i) as [lt|e|gt].
  - destruct i as [|i]. { now destruct (leR_O_contra lt). }
    destruct n as [|n]. { now destruct (leR_O_contra j). }
    now exact (h.2.(below _ _ _ _ _ _) r i (⇓ lt) (⇓ j) a x
      • eq_sym (prescribedBelow n X R r i (⇓ lt) (⇓ j) a x)).
  - destruct e.
    now exact (ruleId n X R d h r l a x • eq_sym
      (faceDownAboveId (deps n X R) (n - r) (sub_leR n r) a x.1 x.2)).
  - destruct r as [|r]. { now destruct (leR_O_contra gt). }
    destruct n as [|n]. { now destruct (leR_O_contra l). }
    now exact (h.2.(above _ _ _ _ _ _) r (⇓ l) i (⇓ gt) a x
      • eq_sym (prescribedAbove n X R r (⇓ l) i (⇓ gt) a x)).
Qed.

Definition reverse n (X : Prefix n.+2) (R : History n.+1 X.1)
  (d : Map n X) i (j : i <= n) := d (n - i) (sub_leR n i).
Definition atDistance n (X : Prefix n.+2) (R : History n.+1 X.1)
  (L : Fillers n X R) i (j : i <= n) (x : cells n X.1) :
  cells n.+1 X := (mkReflFrameAbove (deps n X R) i j x.1 x.2; L i j x.1 x.2).

Lemma reverseInsert n (X : Prefix n.+2) (R : History n.+1 X.1)
  (L : Fillers n X R) i (j : i <= n) x :
  reverse n X R (insert n X R L) i j x = atDistance n X R L i j x.
Proof.
  unfold reverse, insert, prescribed. generalize (sub_leR n (n - i)).
  now rewrite (subSubCancel j).
Qed.

Lemma reverseEq n (X : Prefix n.+2) (R : History n.+1 X.1)
  (d : Map n X) (h : Rule n X R d) i (j : i <= n) (x : cells n X.1) :
  (reverse n X R d i j x).1 = mkReflFrameAbove (deps n X R) i j x.1 x.2.
Proof.
  refine (prescribedEq n X R d h (n - i) (sub_leR n i) x • _).
  unfold prescribed. generalize (sub_leR n (n - i)).
  now rewrite (subSubCancel j).
Qed.

(** The last component of the image is the desired filler after
    transport to the computed frame. *)
Definition recover n (X : Prefix n.+2) (R : History n.+1 X.1)
  (d : Map n X) (h : Rule n X R d) : Fillers n X R :=
  fun i j t y => rew [fun z => Dom (X.2 z)] reverseEq n X R d h i j (t; y) in
    (reverse n X R d i j (t; y)).2.

Lemma insertRecover n (X : Prefix n.+2) (R : History n.+1 X.1)
  (d : Map n X) (h : Rule n X R d) : insert n X R (recover n X R d h) = d.
Proof.
  apply functional_extensionality_dep. intro i. apply spropFunext. intro j.
  apply functional_extensionality. intro x.
  refine (eq_sym (eq_existT_curried (reverseEq n X R d h (n - i) (sub_leR n i) x) eq_refl) • _).
  unfold reverse. generalize (sub_leR n (n - i)).
  now rewrite (subSubCancel j).
Qed.

(** Reversing the index twice also recovers the unshifted
    degeneracy-degeneracy law on the two top layers. *)
Section Composite.
Context (n : nat) (X : Prefix n.+3) (R : History n.+2 X.1).
Let old := atDistance n X.1 R.1 R.2.1.

Lemma reverseTwice (d : Deg n.+1 (cells n.+1 X.1) (cells n.+2 X)) (h : Rule n.+1 X R d)
  q r (i : q <= r) (j : r <= n) (x : cells n X.1.1) :
  reverse n.+1 X R d r.+1 (⇑ j) (old q (i ↕ j) x) =
  reverse n.+1 X R d q (i ↕ ↑ j) (old r j x).
Proof.
  unfold old. rewrite <- 2 reverseInsert.
  unfold reverse. generalize (sub_leR n.+1 q).
  rewrite (subSuccL (i ↕ j)). intro l.
  now exact (h.2.(twice _ _ _ _ _ _) (n - r) (n - q) (subAntitone i) (sub_leR n q) x).
Qed.

Definition coherentTop (L : Fillers n.+1 X R) (h : Rule n.+1 X R (insert n.+1 X R L)) :
  cohReflAboveAboveL (deps2 n X R) L.
Proof.
  intros q r i j d c.
  apply (totalSndEq (B := frame n.+2 X.1) (P := fun z => Dom (X.2 z))).
  pose proof (reverseTwice _ h q r i j (d; c)) as e.
  now rewrite 2 reverseInsert in e.
Defined.
End Composite.

Definition coherent n (X : Prefix n.+2) (R : History n.+1 X.1)
  (L : Fillers n X R) (h : Rule n X R (insert n X R L)) : Coherent n X R L.
Proof.
  destruct n as [|n].
  - now exact tt.
  - now exact (mkCohReflAboveAbovePaintings (deps2 n X R)
      (TopReflCoh2Dep (deps := deps2 n X R) L (coherentTop n X R L h))).
Defined.

Lemma cohAboveAbovePaintingIrrel {p k} (deps: DepsReflCohsSup p k)
  (extra: DepsReflCohsSupExtension p k deps)
  (frames: mkCohReflAboveAboveFrameTypes deps)
  (a b: mkCohReflAboveAbovePaintingTypes deps extra frames): a = b.
Proof.
  revert k deps extra frames a b; induction p; intros k deps extra frames a b.
  - now exact (hunit_ext _ _).
  - destruct a as [a a'], b as [b b'].
    pose proof (IHp _ _ _ _ a b) as e. destruct e.
    apply (f_equal (fun c => (a; c))).
    repeat first [apply functional_extensionality_dep_good; intro
                 |apply spropFunext; intro].
    now apply (mkPainting (mkExtraDeps (CohsExtOfReflCohsSup deps)) _).(UIP).
Qed.

Lemma idUnique n (X Y : HSet) f d (u v : @Identity arity n X Y f d) : u = v.
Proof.
  repeat first [apply functional_extensionality_dep; intro | apply spropFunext; intro].
  now exact X.(UIP).
Qed.

Lemma relationsUnique n (X Y Z : HSet) f g d e
  (p q : @Relations arity n X Y Z f g d e) : p = q.
Proof.
  destruct p, q. f_equal.
  - repeat first [apply functional_extensionality_dep; intro | apply spropFunext; intro].
    now exact Y.(UIP).
  - repeat first [apply functional_extensionality_dep; intro | apply spropFunext; intro].
    now exact Y.(UIP).
  - repeat first [apply functional_extensionality_dep; intro | apply spropFunext; intro].
    now exact Z.(UIP).
Qed.

Lemma ruleUnique n (X : Prefix n.+2) (R : History n.+1 X.1) (d : Map n X)
  (u v : Rule n X R d) : u = v.
Proof.
  destruct n as [|n].
  - now exact (idUnique 0 (cells 0 X.1) (cells 1 X) (faces 0 X) d u v).
  - refine (= idUnique n.+1 (cells n.+1 X.1) (cells n.+2 X) (faces n.+1 X) d u.1 v.1; _).
    now exact (relationsUnique n (cells n X.1.1) (cells n.+1 X.1) (cells n.+2 X)
      (faces n X.1) (faces n.+1 X) (last n X.1 R) d _ _).
Qed.

Section Extension.
Context (n : nat) (X : Prefix n.+2) (R : History n.+1 X.1).

Definition extract (u : LayerData n X R) : {d : Map n X &T Rule n X R d} :=
  (insert n X R u.1; legal n X R u).
Definition rebuild (u : {d : Map n X &T Rule n X R d}) : LayerData n X R :=
  (recover n X R u.1 u.2; coherent n X R (recover n X R u.1 u.2)
    (rew <- [Rule n X R] insertRecover n X R u.1 u.2 in u.2)).

Lemma faithful (u v : LayerData n X R) (e : (extract u).1 = (extract v).1) : u = v.
Proof.
  unshelve refine (= _; _).
  - apply functional_extensionality_dep. intro i. apply spropFunext. intro j.
    apply functional_extensionality_dep. intro t. apply functional_extensionality_dep. intro y.
    apply (totalSndEq (B := frame n.+1 X.1) (P := fun z => Dom (X.2 z)) eq_refl).
    now exact (eq_sym (reverseInsert n X R u.1 i j (t; y))
      • f_equal (fun d => reverse n X R d i j (t; y)) e
      • reverseInsert n X R v.1 i j (t; y)).
  - now apply cohAboveAbovePaintingIrrel.
Qed.

Definition layerEquiv : LayerData n X R ≃ {d : Map n X &T Rule n X R d}.
Proof.
  refine (qinvEquiv extract rebuild _ _).
  - intro u. apply faithful. now exact (insertRecover n X R (extract u).1 (extract u).2).
  - intro u. refine (= insertRecover n X R u.1 u.2; _). now apply ruleUnique.
Defined.
End Extension.
End Layers.
