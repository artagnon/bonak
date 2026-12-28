(** Equivalences as bi-invertible maps: a function carrying a left and a
    right inverse. This is the standard well-behaved form; a quasi-inverse, one
    map serving as both, is what one actually supplies, and converts into it in
    one step. A canonical inverse and its two round trips are read off from
    there.

    The delicate construction is adjointification, needed wherever a proof must
    cancel transports along the round trips: the section is corrected until it
    agrees with the retraction under the map. The rest of the file is the usual
    kit for building and combining equivalences.

    Terminology follows the HoTT book (The Univalent Foundations Program,
    "Homotopy Type Theory: Univalent Foundations of Mathematics", 2013);
    numbered references below are to it. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Logic Tactics SigT.
Import Logic.EqNotations.

Set Primitive Projections.
Set Printing Projections.
Set Universe Polymorphism.

(** Bi-invertible maps (Definition 4.3.1) *)

Record IsEquiv {A B: Type} (f: A -> B) := {
  linv: B -> A;
  linvEq a: linv (f a) = a;
  rinv: B -> A;
  rinvEq b: f (rinv b) = b;
}.

Arguments linv {A B f} _ _.
Arguments linvEq {A B f} _ _.
Arguments rinv {A B f} _ _.
Arguments rinvEq {A B f} _ _.

Record Equiv (A B: Type) := {
  eqvFun: A -> B;
  eqvIsEquiv: IsEquiv eqvFun;
}.

Arguments eqvFun {A B} _ _.
Arguments eqvIsEquiv {A B} _.

Coercion eqvFun: Equiv >-> Funclass.

Infix "≃" := Equiv (at level 70, no associativity) : type_scope.

(** Build an equivalence from a quasi-inverse (Definition 2.4.6). *)

Definition qinvEquiv {A B} (f: A -> B) (g: B -> A)
  (Hgf: forall a, g (f a) = a) (Hfg: forall b, f (g b) = b): A ≃ B := {|
  eqvFun := f;
  eqvIsEquiv := {| linv := g; linvEq := Hgf; rinv := g; rinvEq := Hfg |};
|}.

Arguments qinvEquiv {A B} & f g Hgf Hfg.

(** The canonical inverse: the left inverse, which is also a right inverse
    up to [secEq]. *)

Definition invEq {A B} (e: A ≃ B): B -> A := e.(eqvIsEquiv).(linv).

Definition retEq {A B} (e: A ≃ B) (a: A): invEq e (e a) = a :=
  e.(eqvIsEquiv).(linvEq) a.

Definition linvRinvEq {A B} (e: A ≃ B) (b: B):
  invEq e b = e.(eqvIsEquiv).(rinv) b :=
  eq_sym (f_equal (invEq e) (e.(eqvIsEquiv).(rinvEq) b))
    • e.(eqvIsEquiv).(linvEq) (e.(eqvIsEquiv).(rinv) b).

Definition secEq {A B} (e: A ≃ B) (b: B): e (invEq e b) = b :=
  f_equal e.(eqvFun) (linvRinvEq e b) • e.(eqvIsEquiv).(rinvEq) b.

(** Identity, composition, inverse *)

Definition idEquiv {A}: A ≃ A :=
  qinvEquiv id id (fun _ => eq_refl) (fun _ => eq_refl).

Definition compEquiv {A B C} (e: A ≃ B) (e': B ≃ C): A ≃ C := {|
  eqvFun := fun a => e' (e a);
  eqvIsEquiv := {|
    linv := fun c => e.(eqvIsEquiv).(linv) (e'.(eqvIsEquiv).(linv) c);
    linvEq := fun a =>
      f_equal e.(eqvIsEquiv).(linv) (e'.(eqvIsEquiv).(linvEq) (e a))
        • e.(eqvIsEquiv).(linvEq) a;
    rinv := fun c => e.(eqvIsEquiv).(rinv) (e'.(eqvIsEquiv).(rinv) c);
    rinvEq := fun c =>
      f_equal e'.(eqvFun) (e.(eqvIsEquiv).(rinvEq) (e'.(eqvIsEquiv).(rinv) c))
        • e'.(eqvIsEquiv).(rinvEq) c;
  |};
|}.

Definition symEquiv {A B} (e: A ≃ B): B ≃ A :=
  qinvEquiv (invEq e) e.(eqvFun) (secEq e) (retEq e).

(** Composition follows the diagrammatic order used for morphisms
    and functors. For [e : A ≃ B] and [f : B ≃ C],
    [(e ⨟ᵉ f) x] computes to [f (e x)]. The inverse [e⁻¹] is a
    bundled equivalence whose forward map is [invEq e]. *)
Declare Scope equiv_scope.
Delimit Scope equiv_scope with equiv.
Bind Scope equiv_scope with Equiv.

Infix "⨟ᵉ" := compEquiv (at level 40, left associativity) : equiv_scope.
Notation "e ⁻¹" := (symEquiv e) (at level 1, left associativity, format "e ⁻¹") : equiv_scope.

Local Open Scope equiv_scope.

(** Adjointification

    [IsHAE f] is Definition 4.2.1's [ishae f] written as a record, field for
    field: the inverse [haeInv], the two homotopies [haeRet] and [haeSec] —
    the book's η and ε — and the coherence [haeAdj], its τ. [haeAdj] is
    stated at [f]; Lemma 4.2.2 derives the corresponding coherence at
    [haeInv]. This asymmetry is what *half* adjoint refers to. *)

Record IsHAE {A B: Type} (f: A -> B) := {
  haeInv: B -> A;
  haeRet a: haeInv (f a) = a;
  haeSec b: f (haeInv b) = b;
  haeAdj a: f_equal f (haeRet a) = haeSec (f a);
}.

Arguments haeInv {A B f} _ _.
Arguments haeRet {A B f} _ _.
Arguments haeSec {A B f} _ _.
Arguments haeAdj {A B f} _ _.

(** A quasi-inverse adjusts to a half adjoint equivalence (Theorem 4.2.3):
    keep the retraction, correct the section. *)

Lemma qinvAdj {A B} (u: A -> B) (v: B -> A)
  (Hvu: forall a, v (u a) = a) (Huv: forall b, u (v b) = b) (a: A):
  f_equal u (Hvu a)
  = eq_sym (Huv (u (v (u a)))) • (f_equal u (Hvu (v (u a))) • Huv (u a)).
Proof.
  apply eq_trans_shift_l.
  rewrite (eq_trans_nat_id Huv (f_equal u (Hvu a))), f_equal_compose.
  rewrite <- (eq_id_comm_r (fun a => v (u a)) Hvu a).
  now exact (f_equal (fun p => p • Huv (u a))
    (eq_sym (f_equal_compose (fun a => v (u a)) u (Hvu a)))).
Qed.

Definition toIsHAE {A B} (e: A ≃ B): IsHAE e.(eqvFun) := {|
  haeInv := invEq e;
  haeRet := retEq e;
  haeSec := fun b => eq_sym (secEq e (e (invEq e b)))
    • (f_equal e.(eqvFun) (retEq e (invEq e b)) • secEq e b);
  haeAdj := qinvAdj e.(eqvFun) (invEq e) (retEq e) (secEq e);
|}.

(** Lifting through Σ *)

Definition sigTEquivSnd {A: Type} {B B': A -> Type}
  (eB: forall a, B a ≃ B' a):
  {a: A &T B a} ≃ {a: A &T B' a} :=
  qinvEquiv
    (fun x => (x.1; eB x.1 x.2))
    (fun x => (x.1; invEq (eB x.1) x.2))
    (fun x => (= eq_refl; retEq (eB x.1) x.2))
    (fun x => (= eq_refl; secEq (eB x.1) x.2)).

Lemma sigTEquivFstRet {A A': Type} {B: A' -> Type} (eA: A ≃ A')
  (a: A) (b: B (eA a)):
  rew [fun a => B (eA a)] ((toIsHAE eA).(haeRet) a) in
    (rew <- [B] ((toIsHAE eA).(haeSec) (eA a)) in b) = b.
Proof.
  rewrite rew_map with (P := B) (f := eA.(eqvFun)).
  rewrite ((toIsHAE eA).(haeAdj) a).
  now apply rew_opp_r.
Qed.

Definition sigTEquivFst {A A': Type} {B: A' -> Type} (eA: A ≃ A'):
  {a: A &T B (eA a)} ≃ {a': A' &T B a'} :=
  qinvEquiv (A := {a: A &T B (eA a)}) (B := {a': A' &T B a'})
    (fun x => (eA x.1; x.2))
    (fun x => ((toIsHAE eA).(haeInv) x.1;
      rew <- [B] ((toIsHAE eA).(haeSec) x.1) in x.2))
    (fun x => (= (toIsHAE eA).(haeRet) x.1; sigTEquivFstRet eA x.1 x.2))
    (fun x => (= (toIsHAE eA).(haeSec) x.1;
      rew_opp_r B ((toIsHAE eA).(haeSec) x.1) x.2)).

Definition sigTEquiv {A A': Type} {B: A -> Type} {B': A' -> Type}
  (eA: A ≃ A') (eB: forall a, B a ≃ B' (eA a)):
  {a: A &T B a} ≃ {a': A' &T B' a'} :=
  sigTEquivSnd eB ⨟ᵉ sigTEquivFst eA.

(** Transport as an equivalence *)

Definition rewEquiv {A: Type} (P: A -> Type) {x y: A} (e: x = y):
  P x ≃ P y :=
  qinvEquiv (fun a => rew [P] e in a) (fun b => rew [P] (eq_sym e) in b)
    (fun a => rew_sym_cancel e a) (fun b => rew_sym_cancel_r e b).

(** The equivalence-based injectivity of a map on paths *)

Definition eqvInj {A B: Type} (e: A ≃ B) {x y: A} (q: e x = e y):
  x = y :=
  eq_sym (retEq e x) • (f_equal (invEq e) q • retEq e y).

(** Injectivity on paths as an equivalence

    [f_equal] of an equivalence is an equivalence, inverted by [eqvInj]. The
    round trip at the source is naturality of the retraction; the one at the
    target consumes the half adjoint coherence, so it is stated at [IsHAE]
    and specialised through [toIsHAE]. *)

Lemma haeInjSec {A B: Type} {f: A -> B} (H: IsHAE f) {x y: A} (q: f x = f y):
  f_equal f (eq_sym (H.(haeRet) x) • (f_equal H.(haeInv) q • H.(haeRet) y))
  = q.
Proof.
  rewrite 2 eq_trans_map_distr, <- eq_sym_map_distr.
  rewrite 2 H.(haeAdj), f_equal_compose.
  rewrite <- (eq_trans_nat_id H.(haeSec) q).
  now apply eq_trans_sym_cancel_l.
Defined.

Lemma fEqualRet {A B: Type} (e: A ≃ B) {x y: A} (p: x = y):
  eqvInj e (f_equal e.(eqvFun) p) = p.
Proof.
  unfold eqvInj.
  rewrite f_equal_compose.
  rewrite <- (eq_trans_nat_id (retEq e) p).
  now apply eq_trans_sym_cancel_l.
Defined.

Lemma fEqualSec {A B: Type} (e: A ≃ B) {x y: A} (q: e x = e y):
  f_equal e.(eqvFun) (eqvInj e q) = q.
Proof.
  now exact (haeInjSec (toIsHAE e) q).
Defined.

Definition eqvInjEquiv {A B: Type} (e: A ≃ B) {x y: A}:
  (e x = e y) ≃ (x = y) :=
  qinvEquiv (fun q: e x = e y => eqvInj e q) (fun p => f_equal e.(eqvFun) p)
    (fEqualSec e) (fEqualRet e).

(** A dependent family of pairs is a pair of dependent families. *)

Definition sigTPiEquiv {I: Type} {X: I -> Type}
  {P: forall i, X i -> Type}:
  {x: forall i, X i &T forall i, P i (x i)}
    ≃ (forall i, {x: X i &T P i x}) :=
  qinvEquiv (fun z i => (z.1 i; z.2 i))
    (fun z => (fun i => (z i).1; fun i => (z i).2))
    (fun _ => eq_refl) (fun _ => eq_refl).

(** A path between dependent pairs consists of a path in the base and
    a path in the fibre after transport. *)

Definition sigTPathEquiv {X: Type} {P: X -> Type}
  (u v: {x: X &T P x}):
  (u = v) ≃ {p: u.1 = v.1 &T rew [P] p in u.2 = v.2}.
Proof.
  refine (qinvEquiv (fun p => (projT1_eq p; projT2_eq p))
    (fun p => eq_sigT_uncurried u v p) _ _).
  - intro p. now destruct p, u.
  - destruct u as [x a], v as [y b]; intros [p q]; cbn in p, q.
    now destruct q, p.
Defined.
