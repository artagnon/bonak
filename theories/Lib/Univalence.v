Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Logic Tactics Equiv.
Import Logic.EqNotations.

Polymorphic Definition idToEquiv {A B: Type} (e: A = B): A ≃ B :=
  rew [Equiv A] e in idEquiv.

Polymorphic Axiom univalence: forall A B: Type, IsEquiv (@idToEquiv A B).

Polymorphic Definition uaEquiv (A B: Type): (A = B) ≃ (A ≃ B) :=
  {| eqvFun := @idToEquiv A B; eqvIsEquiv := univalence A B |}.

Polymorphic Definition ua {A B: Type} (e: A ≃ B): A = B := invEq (uaEquiv A B) e.

Polymorphic Lemma idToEquivRew {A B: Type} (e: A = B) (a: A):
  idToEquiv e a = rew [fun T: Type => T] e in a.
Proof.
  now destruct e.
Qed.

Polymorphic Lemma uaRew {A B: Type} (e: A ≃ B) (a: A):
  rew [fun T: Type => T] (ua e) in a = e a.
Proof.
  rewrite <- idToEquivRew.
  now exact (f_equal (fun E: A ≃ B => E a) (secEq (uaEquiv A B) e)).
Qed.

(** Induction on equivalences. *)

Polymorphic Definition equivInd {A: Type}
  (P: forall B: Type, A ≃ B -> Type) (h: P A idEquiv)
  {B: Type} (e: A ≃ B): P B e.
Proof.
  refine (rew [P B] (secEq (uaEquiv A B) e) in _).
  change (P B (idToEquiv (ua e))).
  generalize (ua e). intros p. destruct p. now exact h.
Defined.
