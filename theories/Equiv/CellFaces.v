(** The cell at a stage can be read as a frame with a painting or as a
    single painting over the empty frame. Moving layers between them
    commutes with the faces. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT HSet Equiv Funext.
From Bonak.νSet Require Import Layer νSet.
From Bonak.Equiv Require Import FrameMatching.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Module CellFaces (A : LayerSig) (Core : νSetSig A).
Module Export M := FrameMatching A Core.
Import A Core.

Definition lastFace {p k} (D : DepsCohs p k) (a : arity)
  (d : mkFrame (mkDepsRestr (depsCohs := D))) : mkCell D :=
  (mkRestrFrame (depsCohs := D) 0 leR_O a d.1; nth d.2 a).

(** The top layer has distance zero. Passing to the preceding frame
    lowers the distance by one and moves one layer into the painting. *)
Fixpoint rawFace {p k} (D : DepsCohs p k) (j : nat) (a : arity)
  (d : mkFrame (mkDepsRestr (depsCohs := D))) {struct j} : mkCell D.
Proof.
  destruct j as [|j].
  - now exact (lastFace D a d).
  - destruct p as [|p].
    + now exact (lastFace D a d).
    + now exact (invEq (moveLayer D) (rawFace p k.+1 D.(1)%depscohs j a d.1)).
Defined.

(** Project before recursing so the face is independent of the
    unused top filler even at a variable distance. *)
Abbreviation faceDown D := (rawFace D.(_depsCohs)).

Definition mkRestrCell {p k} (D : DepsCohs2 p k) q (i : q <= k) (a : arity)
  (x : mkCell (upperDeps D)) : mkCell D.(_depsCohs) :=
  (mkRestrFrame (depsCohs := D.(_depsCohs)) q i a x.1;
    mkRestrPainting D.(_extraDepsCohs) q i a x.1 x.2).

Section Compare.
Context {n} {T : DepsCohs2 n 0}.

(** The two equivalences follow the same descent at adjacent
    levels. At the top, only the upper cell needs a layer moved. *)
Fixpoint lowerCellEquiv {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  mkCell T.(_depsCohs) ≃ mkCell D.(_depsCohs) :=
  match c with
  | here => idEquiv
  | @down _ _ _ _ D c => lowerCellEquiv c ⨟ᵉ moveLayer D.(_depsCohs)
  end.

Fixpoint upperCellEquiv {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  mkCell (mkDepsCohs T) ≃ mkCell (upperDeps D) :=
  match c with
  | here => moveLayer (mkDepsCohs T)
  | @down _ _ _ _ D c => upperCellEquiv c ⨟ᵉ moveLayer (upperDeps D)
  end.

Local Lemma remainingFace {p k} {D : DepsCohs2 p k} (c : Descent T D) j a
  (x : mkCell (mkDepsCohs T)) :
  lowerCellEquiv c (faceDown T (k + j) a x.1) =
  faceDown D j a ((upperCellEquiv c x).1; (upperCellEquiv c x).2.1).
Proof.
  revert j. induction c; intro j.
  - now reflexivity.
  - cbn [add]. rewrite (plus_n_Sm k j).
    now exact (f_equal (moveLayer D.(_depsCohs)) (IHc j.+1)).
Qed.

(** At distance [k - q] the face in the original frame becomes the
    restriction at position [q] after moving [k] layers. *)
Lemma faceSquare {p k} {D : DepsCohs2 p k} (c : Descent T D) q (i : q <= k) a
  (x : mkCell (mkDepsCohs T)) :
  lowerCellEquiv c (faceDown T (k - q) a x.1) = mkRestrCell D q i a (upperCellEquiv c x).
Proof.
  revert q i. induction c; intros [|q] i.
  - now reflexivity.
  - now destruct (leR_O_contra i).
  - pose proof (remainingFace (down c) 0 a x) as h.
    rewrite <- plus_n_O in h. rewrite sub0r. now exact h.
  - now exact (f_equal (moveLayer D.(_depsCohs)) (IHc q (⇓ i))).
Qed.

End Compare.

Lemma lowerCellRaise {n} {T : DepsCohs2 n 0} (F : TopFrame T -> HSet)
  {p k} {D : DepsCohs2 p k} (c : Descent T D)
  (x : mkCell (mkDepsCohs T)) :
  lowerCellEquiv (down (raiseDescent F c)) x = upperCellEquiv c x.
Proof.
  induction c.
  - now reflexivity.
  - now exact (f_equal (moveLayer (upperDeps D)) IHc).
Qed.

Lemma upperCellRaise {n} {T : DepsCohs2 n 0} (F : TopFrame T -> HSet)
  {p k} {D : DepsCohs2 p k} (c : Descent T D) (x : {d & F d}) :
  upperCellEquiv (down (raiseDescent F c)) x = cellEquiv F c x.
Proof.
  induction c.
  - now reflexivity.
  - now exact (f_equal (regroup (carryExtension F c)) IHc).
Qed.

End CellFaces.
