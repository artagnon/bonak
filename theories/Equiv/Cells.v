(** The cell at a stage can be read as a frame with a painting or as a
    single painting over the empty frame. Moving layers between them
    commutes with the faces. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT HSet Equiv Funext.
From Bonak.νSet Require Import Layer νSet.
From Bonak.Equiv Require Import Matching.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Module FacesOn (A : LayerSig) (Core : νSetSig A).
Module Export M := Matching.Matching A Core.
Import A Core.

Definition Total {p k} (D : DepsCohs p k) :=
  hsigT (A := mkFrame D.(_deps)) (mkPainting D.(_extraDeps)).

Definition move {p k} (D : DepsCohs p.+1 k) : Total D ≃ Total (proj1DepsCohs D) :=
  qinvEquiv (fun t => (t.1.1; (t.1.2; t.2))) (fun u => ((u.1; u.2.1); u.2.2))
    (fun _ => eq_refl) (fun _ => eq_refl).

Definition lastFace {p k} (D : DepsCohs p k) (a : arity)
  (d : mkFrame (next D)) : Total D :=
  (mkRestrFrame (depsCohs := D) 0 leR_O a d.1; nth d.2 a).

(** The top layer has distance zero. Passing to the preceding frame
    lowers the distance by one and moves one layer into the painting. *)
Fixpoint rawFace {p k} (D : DepsCohs p k) (j : nat) (a : arity)
  (d : mkFrame (next D)) {struct j} : Total D.
Proof.
  destruct j as [|j].
  - now exact (lastFace D a d).
  - destruct p as [|p].
    + now exact (lastFace D a d).
    + now exact (invEq (move D) (rawFace p k.+1 (proj1DepsCohs D) j a d.1)).
Defined.

Definition faceDown {p k} (D : DepsCohs2 p k) := rawFace D.(_depsCohs).

Definition restrict {p k} (D : DepsCohs2 p k) q (i : q <= k) (a : arity)
  (x : Total (up D)) : Total D.(_depsCohs) :=
  (mkRestrFrame (depsCohs := D.(_depsCohs)) q i a x.1;
    mkRestrPainting D.(_extraDepsCohs) q i a x.1 x.2).

Section Compare.
Context {n} {T : DepsCohs2 n 0}.

Fixpoint lower {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  Total T.(_depsCohs) ≃ Total D.(_depsCohs) :=
  match c with
  | here => idEquiv
  | @down _ _ _ _ D c => lower c ⨟ᵉ move D.(_depsCohs)
  end.

Fixpoint upper {p k} {D : DepsCohs2 p k} (c : Descent T D) :
  Total (mkDepsCohs T) ≃ Total (up D) :=
  match c with
  | here => move (mkDepsCohs T)
  | @down _ _ _ _ D c => upper c ⨟ᵉ move (up D)
  end.

Lemma remaining {p k} {D : DepsCohs2 p k} (c : Descent T D) j a
  (x : Total (mkDepsCohs T)) :
  lower c (faceDown T (k + j) a x.1) =
  faceDown D j a ((upper c x).1; (upper c x).2.1).
Proof.
  revert j. induction c; intro j.
  - now reflexivity.
  - cbn [add]. rewrite (plus_n_Sm k j).
    now exact (f_equal (move D.(_depsCohs)) (IHc j.+1)).
Qed.

(** At distance [k - q] the face in the original frame becomes the
    restriction at position [q] after moving [k] layers. *)
Lemma faceSquare {p k} {D : DepsCohs2 p k} (c : Descent T D) q (i : q <= k) a
  (x : Total (mkDepsCohs T)) :
  lower c (faceDown T (k - q) a x.1) = restrict D q i a (upper c x).
Proof.
  revert q i. induction c; intros [|q] i.
  - now reflexivity.
  - now destruct (leR_O_contra i).
  - pose proof (remaining (down c) 0 a x) as h.
    rewrite <- plus_n_O in h. rewrite sub0r. now exact h.
  - now exact (f_equal (move D.(_depsCohs)) (IHc q (⇓ i))).
Qed.

End Compare.

Section Adjacent.
Context {n} {T : DepsCohs2 n 0}.
Context (F : Frame T -> HSet).
Lemma lowerRaise {p k} {D : DepsCohs2 p k} (c : Descent T D)
  (x : Total (mkDepsCohs T)) :
  lower (down (raise F c)) x = upper c x.
Proof.
  induction c.
  - now reflexivity.
  - now exact (f_equal (move (up D)) IHc).
Qed.

Lemma upperRaise {p k} {D : DepsCohs2 p k} (c : Descent T D) (x : hsigT F) :
  upper (down (raise F c)) x = flatten F c x.
Proof.
  induction c.
  - now reflexivity.
  - now exact (f_equal (regroup (carry F c)) IHc).
Qed.
End Adjacent.
End FacesOn.
