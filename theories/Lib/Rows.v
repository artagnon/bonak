(** Finite rows of dependent data.

    Over a sequence of prefixes [X], one new entry of type [P n x]
    is available at each successor [x : X (S n)]. A compatible family
    of rows is determined by one such entry at each level. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT Equiv Funext HSet Contractible
  Limit SequentialLimit.
Import Logic.EqNotations.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Universe Polymorphism.
Unset Universe Minimization ToSet.

Definition limitEquiv {T : Chain} (u : T.(stage) 0) (h : Contr (T.(stage) 0)) :
  Limit T 0 u ≃ SequentialLimit (T.(stage)) (fun n => @bond T n).
Proof.
  unshelve refine (qinvEquiv (fun L => (fun n => L.(approx) n leR_O;
      fun n => L.(approxS) n leR_O leR_O))
    (fun z => @limit T 0 u (fun n _ => z.1 n)
      (eq_sym (h.2 (z.1 0)) • h.2 u) (fun n _ _ => z.2 n)) _ _).
  - intros [x e r]. cbn. now rewrite (contrUIP h _ e).
  - now intros [x r].
Defined.

(** [None] denotes the last rank of a nonempty prefix. [Some] includes
    each earlier rank without changing its number. *)
Inductive option (A: Type) : Type := Some: A -> option A | None: option A.
Arguments Some {A} _.
Arguments None {A}.

Fixpoint Index (n: nat): Type :=
  match n with
  | 0 => Empty_set
  | S n => option (Index n)
  end.

Fixpoint rank {n: nat}: Index n -> nat :=
  match n as k return Index k -> nat with
  | 0 => fun i => match i with end
  | S k => fun i =>
      match i with
      | None => k
      | Some j => @rank k j
      end
  end.

Local Lemma transSymCancelR2 {T: Type} {x y z: T} (p: x = y) (q: z = y):
  (p • eq_sym q) • q = p.
Proof. now destruct q. Defined.

(** A compatible family of sections on finite prefixes determines one section
    on all natural numbers. Its coherence paths are retained for arbitrary [B]. *)
Definition SectionLimit (B: nat -> Type): Type :=
  SequentialLimit (fun n => forall i: Index n, B (rank i)) (fun n x i => x (Some i)).

Definition restrictSections {B: nat -> Type} (p: forall k, B k): SectionLimit B :=
  ((fun n i => p (rank i)); fun n => eq_refl).

Definition assembleSections {B: nat -> Type} (c: SectionLimit B): forall k, B k :=
  fun n => c.1 (S n) None.

Fixpoint restrictAssembleSectionAt {B: nat -> Type} (c: SectionLimit B) (n: nat):
  forall i: Index n, assembleSections c (rank i) = c.1 n i :=
  match n as n0 return forall i: Index n0,
    assembleSections c (rank i) = c.1 n0 i with
  | 0 => fun i => match i with end
  | S k => fun i =>
      match i with
      | Some j => restrictAssembleSectionAt c k j • eq_sym (happly (c.2 k) j)
      | None => eq_refl
      end
  end.

Definition restrictAssembleSectionStage {B: nat -> Type} (c: SectionLimit B) n:
  (restrictSections (assembleSections c)).1 n = c.1 n :=
  functional_extensionality_dep_good _ _ (restrictAssembleSectionAt c n).

Lemma restrictAssembleSectionBond {B: nat -> Type} (c: SectionLimit B) n:
  f_equal (fun x: forall i: Index (S n), B (rank i) => fun i => x (Some i))
    (restrictAssembleSectionStage c (S n)) • c.2 n = restrictAssembleSectionStage c n.
Proof.
  apply happlyInj; intro i. unfold happly.
  rewrite eq_trans_map_distr.
  refine (f_equal (fun q => q • happly (c.2 n) i)
    (f_equal_compose
      (fun x: forall i: Index (S n), B (rank i) => fun i => x (Some i))
      (fun x: forall i: Index n, B (rank i) => x i) (restrictAssembleSectionStage c (S n))
      • f_equal__functional_extensionality_dep_good
          (restrictAssembleSectionAt c (S n)) (Some i)) • _).
  refine (transSymCancelR2 (restrictAssembleSectionAt c n i) (happly (c.2 n) i) • _).
  symmetry. unfold restrictAssembleSectionStage.
  now exact (f_equal__functional_extensionality_dep_good (restrictAssembleSectionAt c n) i).
Defined.

Lemma restrictAssembleSections {B: nat -> Type} (c: SectionLimit B):
  restrictSections (assembleSections c) = c.
Proof.
  apply (sequentialLimitEq _ _ (restrictAssembleSectionStage c)); intro n.
  cbn. rewrite eq_trans_refl_l. now apply restrictAssembleSectionBond.
Defined.

Definition sectionLimitEquiv {B: nat -> Type}: (forall k, B k) ≃ SectionLimit B :=
  qinvEquiv restrictSections assembleSections (fun p => eq_refl) restrictAssembleSections.

Definition snocEquiv {n} (B : Index (S n) -> Type) :
  (forall i, B i) ≃ {_: forall i, B (Some i) &T B None}.
Proof.
  unshelve refine (qinvEquiv (fun f => (fun i => f (Some i); f None))
    (fun x i => match i as j return B j with Some j => x.1 j | None => x.2 end) _ _).
  - intro f. apply functional_extensionality_dep. now intros [i|].
  - now intros [x y].
Defined.

Section Rows.
Context {X : nat -> Type} (r : forall n, X (S n) -> X n)
  (P : forall n, X (S n) -> Type).

Fixpoint Row n : X n -> Type :=
  match n as k return X k -> Type with
  | 0 => fun _ => unit
  | S k => fun x => {_: Row k (r k x) &T P k x}
  end.

Definition drop n (x : X (S n)) (y : Row (S n) x) : Row n (r n x) := y.1.

Section Along.
Variable c : SequentialLimit X r.
Definition At n := P n (c.1 (S n)).

Fixpoint rowEquiv n : (forall i : Index n, At (rank i)) ≃ Row n (c.1 n).
Proof.
  destruct n as [|n].
  - refine (qinvEquiv (fun _ => tt) (fun _ (i : Index 0) => match i with end) _ _).
    + intro f. apply functional_extensionality_dep. now intros [].
    + now intros [].
  - refine (snocEquiv (n := n) (fun i => At (rank i)) ⨟ᵉ _).
    refine (sigTEquiv (rowEquiv n ⨟ᵉ rewEquiv (Row n) (eq_sym (c.2 n))) _).
    now intro; exact idEquiv.
Defined.

Definition rowLimit : (forall n, At n) ≃ SequentialLimitFiber Row r drop c.
Proof.
  refine (sectionLimitEquiv
    ⨟ᵉ @sequentialLimitEquiv (fun n => forall i : Index n, At (rank i)) (fun n => Row n (c.1 n))
      (fun n f i => f (Some i))
      (fun n y => rew [Row n] c.2 n in drop n _ y) rowEquiv _).
  intros n f. now exact (eq_sym (rew_opp_r (Row n) (c.2 n)
    (rowEquiv n (fun i => f (Some i))))).
Defined.
End Along.

Definition addRow :
  {c : SequentialLimit X r &T forall n, At c n}
    ≃ SequentialLimit (fun n => {x : X n &T Row n x})
      (fun n t => (r n t.1; drop n t.1 t.2)) :=
  sigTEquivSnd rowLimit ⨟ᵉ (sequentialLimitSigmaEquiv (P := Row) r drop)⁻¹.
End Rows.

(** A constant entry type gives ordinary finite sequences. *)
Definition Values (U : Type) := Row (X := fun _ => unit)
  (fun _ _ => tt) (fun _ _ => U).
Definition values (U : Type) n := Values U n tt.
Definition shorten (U : Type) n (x : values U (S n)) : values U n := x.1.

Definition valueLimit (U : Type) :
  (nat -> U) ≃ SequentialLimit (values U) (shorten U) :=
  rowLimit (X := fun _ => unit) (fun _ _ => tt) (fun _ _ => U)
    ((fun _ => tt); fun _ => eq_refl).

(** A row whose first entry is contractible carries exactly the data
    of the remaining entries. *)
Definition unpad (Q : nat -> Type) (z : Contr (Q 0)) :
  (forall n, Q (S n)) ≃ (forall n, Q n).
Proof.
  refine (qinvEquiv (fun f n => match n as k return Q k with
    | 0 => z.1 | S k => f k end) (fun g n => g (S n)) (fun _ => eq_refl) _).
  intro g. apply functional_extensionality_dep. intros [|n].
  - now apply z.2.
  - now reflexivity.
Defined.

(** Appending one dependent row commutes with forming the limit. *)
Definition appendRow {X : nat -> Type} {r : forall n, X (S n) -> X n}
  {A : Type} (e : A ≃ SequentialLimit X r) (P : forall n, X (S n) -> Type)
  (B : A -> Type) (f : forall a, B a ≃ (forall n, P n ((e a).1 (S n)))) :
  {a : A &T B a}
    ≃ SequentialLimit (fun n => {x : X n &T Row r P n x})
      (fun n t => (r n t.1; t.2.1)) :=
  sigTEquiv (B' := fun c => forall n, At r P c n) e f ⨟ᵉ addRow r P.
