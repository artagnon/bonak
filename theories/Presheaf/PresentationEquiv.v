(** Two face presentations are equal if their cells correspond
    level by level and these equivalences commute with all face maps. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics Funext HSet Equiv.

From Bonak.νSet Require Import Layer.
From Bonak.Presheaf Require Import Presentation.

Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Module PresentationEquiv (A: LayerSig).
Import A.

(** Equivalence of face presentations *)
Record PresentationEquiv (psh psh': νSetPresentation arity) := {
  F0Equiv n: psh.(F0) n ≃ psh'.(F0) n;
  FaceEquiv n q (Hq: q <= n) (ε: arity) (X: psh.(F0) n.+1):
    F0Equiv n (psh.(Face) n q Hq ε X) =
    psh'.(Face) n q Hq ε (F0Equiv n.+1 X)
}.

Local Lemma rew_face_app {Ar: Type} {F01 F02: nat -> HSet} (e: F01 = F02)
  (h: forall n q (Hq: q <= n) (ε: Ar), F01 n.+1 -> F01 n)
  n q (Hq: q <= n) (ε: Ar) (Y: F02 n.+1):
  (rew [fun F0: nat -> HSet =>
     forall n q (Hq: q <= n) (ε: Ar), F0 n.+1 -> F0 n] e in h)
    n q Hq ε Y =
  rew [fun F0: nat -> HSet => (F0 n).(Dom)] e in
    (h n q Hq ε
      (rew [fun F0: nat -> HSet => (F0 n.+1).(Dom)] (eq_sym e) in Y)).
Proof.
  now destruct e.
Qed.

(** Apply [rew_face_app] and project the equality of families at
    the two adjacent levels. The computation rule for function
    extensionality gives the paths [hsetEq] at those levels, so
    [hsetEqRew] and [hsetEqRewSym] reduce transport to the maps of
    the levelwise equivalences. *)
Lemma presentationFaceEquivEq {psh1 psh2: νSetPresentation arity}
  (E: PresentationEquiv psh1 psh2):
  rew [fun F0: nat -> HSet =>
    forall n q (Hq: q <= n) (ε: arity), F0 n.+1 -> F0 n]
    (functional_extensionality_dep_good _ _
      (fun n => hsetEq (F0Equiv _ _ E n))) in psh1.(Face) = psh2.(Face).
Proof.
  apply functional_extensionality_dep_good; intro n.
  apply functional_extensionality_dep_good; intro q.
  apply spropFunext; intro Hq.
  apply functional_extensionality_dep_good; intro ε.
  apply functional_extensionality_dep_good; intro Y.
  rewrite rew_face_app.
  rewrite (rew_map (fun h: HSet => h.(Dom)) (fun F0: nat -> HSet => F0 n)).
  rewrite (rew_map (fun h: HSet => h.(Dom)) (fun F0: nat -> HSet => F0 n.+1)).
  rewrite <- eq_sym_map_distr.
  rewrite 2 (f_equal__functional_extensionality_dep_good (B := fun _ : nat => HSet)).
  cbv beta.
  rewrite hsetEqRew, hsetEqRewSym.
  refine (FaceEquiv _ _ E n q Hq ε (invEq (F0Equiv _ _ E n.+1) Y) • _).
  now exact (f_equal (psh2.(Face) n q Hq ε) (secEq (F0Equiv _ _ E n.+1) Y)).
Qed.

Lemma presentationEquivEq {psh1 psh2: νSetPresentation arity} (E: PresentationEquiv psh1 psh2):
  psh1 = psh2.
Proof.
  exact (presentationEqIntro psh1 psh2 _ (presentationFaceEquivEq E)).
Qed.

End PresentationEquiv.

Module PresentationEquivSimplicial := PresentationEquiv SimplicialLayer.
Module PresentationEquivCubical := PresentationEquiv CubicalLayer.
