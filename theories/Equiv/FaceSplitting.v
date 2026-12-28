(** Splitting face data at the least index, including the exchange
    equations, and contracting the choices determined by that face. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT Equiv Funext HSet.
Import Logic.EqNotations.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Definition atZero (P : forall q, q <= 0 -> Type) :
  (forall q i, P q i) ≃ P 0 leR_O.
Proof.
  unshelve refine (qinvEquiv (fun f => f 0 leR_O) _ _ _).
  - intros x [|q] i.
    + now exact x.
    + now destruct (leR_O_contra i).
  - intro f. apply functional_extensionality_dep. intros [|q]; apply spropFunext; intro i.
    + now reflexivity.
    + now destruct (leR_O_contra i).
  - now intros.
Defined.

Definition splitFace {n} (P : forall q, q <= n.+1 -> Type) :
  (forall q i, P q i)
    ≃ {_: P 0 leR_O &T forall q (i : q <= n), P q.+1 (⇑ i)}.
Proof.
  unshelve refine (qinvEquiv (fun f => (f 0 leR_O; fun q i => f q.+1 (⇑ i))) _ _ _).
  - intros [x g] [|q] i.
    + now exact x.
    + now exact (g q (⇓ i)).
  - intro f. apply functional_extensionality_dep. now intros [|q].
  - now intros [x g].
Defined.

Definition splitExchange {n} (P : forall q, q <= n.+1 -> forall r, r <= q -> Type) :
  (forall q i r j, P q i r j)
    ≃ {_: forall q i, P q i 0 leR_O &T
       forall q (i : q <= n) r (j : r <= q), P q.+1 (⇑ i) r.+1 (⇑ j)}.
Proof.
  unshelve refine (qinvEquiv
    (fun f => (fun q i => f q i 0 leR_O; fun q i r j => f q.+1 (⇑ i) r.+1 (⇑ j))) _ _ _).
  - intros [x g] q i [|r] j.
    + now exact (x q i).
    + destruct q as [|q].
      * now destruct (leR_O_contra j).
      * now exact (g q (⇓ i) r (⇓ j)).
  - intro f. apply functional_extensionality_dep. intro q. apply spropFunext. intro i.
    apply functional_extensionality_dep. intros [|r].
    + now reflexivity.
    + apply spropFunext. intro j. destruct q.
      * now destruct (leR_O_contra j).
      * now reflexivity.
  - now intros [x g].
Defined.

Definition fiberAt {A : Type} (P : A -> Type) (c : Contr A) (a : A) :
  P a ≃ {b : A &T P b}.
Proof.
  pose (h := fun b => eq_sym (c.2 a) • c.2 b).
  refine (qinvEquiv (fun x => (a; x))
    (fun y => rew [P] (eq_sym (h y.1)) in y.2) _ _).
  - intro x. change (rew [P] (eq_sym (h a)) in x = x).
    now rewrite (contrUIP c (eq_sym (h a)) eq_refl).
  - intros [b y]. refine (= h b; _). now apply rew_opp_r.
Defined.

(** Expose the frame and its last layer as successive arguments. *)
Definition splitBasePair {X : Type} {Y : X -> Type} {Z : forall x, Y x -> Type} :
  {u : {x : X &T Y x} &T Z u.1 u.2} ≃ {x : X &T {y : Y x &T Z x y}} :=
  qinvEquiv (fun u => (u.1.1; (u.1.2; u.2)))
    (fun t => ((t.1; t.2.1); t.2.2)) (fun _ => eq_refl) (fun _ => eq_refl).

Definition pointFiber {I : Type} {B : I -> Type} {L : Type}
  (e : L ≃ (forall i, B i)) (x : forall i, B i) :
  Contr {l : L &T forall i, x i = e l i}.
Proof.
  pose (E := sigTEquivFst (B := fun y => forall i, x i = y i) e).
  refine (retractContr E (invEq E) (retEq E) _).
  exists (x; fun _ => eq_refl). intros [y p]. now apply homContr1.
Defined.

Definition sigContr {I : Type} {B : I -> Type} {P : forall i, B i -> Type}
  (c : forall i, Contr {b : B i &T P i b}) :
  Contr {b : forall i, B i &T forall i, P i (b i)} :=
  retractContr sigTPiEquiv (invEq sigTPiEquiv) (retEq sigTPiEquiv) (piContr c).

Definition changeMap {A B} (e : A ≃ B) (f : A -> B) (p : forall a, e a = f a) :
  IsEquiv f := rew [@IsEquiv A B] (functional_extensionality _ _ p) in e.(eqvIsEquiv).

Definition sSigContr {I : SProp} {B : I -> Type} {P : forall i, B i -> Type}
  (c : forall i, Contr {b : B i &T P i b}) :
  Contr {b : forall i, B i &T forall i, P i (b i)}.
Proof.
  refine (retractContr (B := forall i, {b : B i &T P i b})
    (fun (z : {b : forall i, B i &T forall i, P i (b i)}) i => (z.1 i; z.2 i))
    (fun f => (fun i => (f i).1; fun i => (f i).2))
    (fun _ => eq_refl) _).
  exists (fun i => (c i).1). intro f. apply spropFunext.
  intro i. now apply (c i).2.
Defined.

Definition sPointwise {I : SProp} {B C : I -> Type}
  (f : forall i, B i -> C i) (e : forall i, IsEquiv (f i)) :
  IsEquiv (fun (g : forall i, B i) i => f i (g i)).
Proof.
  unshelve refine (Build_IsEquiv _ _ _ (fun g i => (e i).(linv) (g i)) _
    (fun g i => (e i).(rinv) (g i)) _).
  - intro g. apply spropFunext. intro i. now apply linvEq.
  - intro g. apply spropFunext. intro i. now apply rinvEq.
Defined.

(** A dependent path in a pair with a set-valued first component. *)
Definition pathOverSet {A : Type} {P : A -> HSet}
  (Q : {a : A &T P a} -> Type) {x y : A} (h : x = y)
  {u : P x} {v : P y} (b : rew [fun a => P a] h in u = v)
  (c : Q (x; u)) (d : Q (y; v)) :
  (rew [Q] (= h; b) in c = d)
    ≃ (rew [fun a => {l : P a &T Q (a; l)}] h in (u; c) = (v; d)).
Proof.
  destruct h.
  destruct b.
  now exact (fiberAt (fun e => rew [fun l => Q (x; l)] e in c = d)
    (eq_refl; fun _ => (P x).(UIP)) eq_refl
    ⨟ᵉ (sigTPathEquiv (P := fun l => Q (x; l)) (u; c) (u; d))⁻¹).
Defined.

Definition sPiEquiv {I : SProp} {B C : I -> Type}
  (e : forall i, B i ≃ C i) : (forall i, B i) ≃ (forall i, C i) :=
  {| eqvFun := fun g i => e i (g i);
     eqvIsEquiv := sPointwise (fun i => (e i).(eqvFun)) (fun i => (e i).(eqvIsEquiv)) |}.

(** After splitting a boundary, proof-irrelevant fields can be omitted
    from the comparison with the inverse. *)
Lemma inverseOverProp {X Y : Type} {P : Y -> Type}
  (e : X ≃ {y : Y &T P y}) (h : forall y (a b : P y), a = b)
  (z : {y : Y &T P y}) (x : X) (p : z.1 = (e x).1) :
  invEq e z = x.
Proof.
  apply (eqvInj e). refine (secEq e z • _).
  refine (= p; _). now apply h.
Qed.
