(** Chains and their ω-limits

    A [Chain] is a sequence of types [stage l], each of which extends
    the one below by a single [datum]: [extend] pairs a stage with a datum
    over it, and [bond] and [head] split a stage one level up back into the
    stage below and the datum over it. The laws [bondExtend] and
    [headExtend] recover the two components of an extended stage, and
    [extendHead] recovers a stage from its two components, so [extend] and
    the pair of [bond] and [head] are mutually inverse and [stage l.+1] is
    a Σ-type over [stage l] up to the given equivalence. [bondExtendHead]
    is the triangle identity relating [bondExtend] and [extendHead].

    Its ω-limit is a structure of unbounded height: a [Limit] over a stage
    [s] at level [n] is a coherent family of stages, one at every level at
    or above [n], starting at [s] and agreeing with the truncation of the
    level above. The datum at each level is recovered by [this], and [next]
    moves one level up, so a limit is consumed like the infinite nesting it
    denotes while being finite data at every level. Limits are built either
    from an already coherent family ([ofChain]) or by iterating a
    datum-producing function ([ana]).

    The laws are fields: [stage l.+1] is a computed type, so it
    cannot be required to be a literal Σ-type over [stage l]. When an
    instance discharges them all by [eq_refl] — which
    Σ-eta for primitive records gives whenever its stages really are nested
    Σ-types — the derived operations reduce, and [this] and [next] of an
    [ana] compute to the datum-producing function; for an arbitrary
    chain, [thisAna] states this up to [headExtend].

    [limitEqIntro] is the extensionality principle: two limits over the
    same stage are equal as soon as their families of stages are, coherently
    with the two fields. It assumes functional extensionality.
    [limitEqOfChain] derives it from a chain of paths between the finite
    unfoldings, each extending the one below by a path between the data,
    and [limitEqOfPositions] runs such a chain over a family of positions
    standing in for the unfoldings of the first limit. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics Funext SigT Equiv.
Import Logic.EqNotations.

Set Primitive Projections.
Set Printing Projections.

Record Chain := {
  stage: nat -> Type;
  datum: forall l, stage l -> Type;
  extend: forall l (s: stage l), datum l s -> stage l.+1;
  bond: forall l, stage l.+1 -> stage l;
  head: forall l (t: stage l.+1), datum l (bond l t);
  bondExtend: forall l (s: stage l) (d: datum l s), bond l (extend l s d) = s;
  headExtend: forall l (s: stage l) (d: datum l s),
    rew [datum l] bondExtend l s d in head l (extend l s d) = d;
  extendHead: forall l (t: stage l.+1), extend l (bond l t) (head l t) = t;
  bondExtendHead: forall l (t: stage l.+1),
    bondExtend l (bond l t) (head l t) = f_equal (bond l) (extendHead l t);
}.

Arguments stage _ _: clear implicits.
Arguments datum {_} _ _.
Arguments extend {_ _} _ _.
Arguments bond {_ _} _.
Arguments head {_ _} _.

(** A limit over [s] is a coherent family of stages: one stage at every
    level at or above [n], agreeing with [s] at [n] and with its own
    truncation one level down. *)

Record Limit (T: Chain) n (s: T.(stage) n): Type := limit {
  approx l: n <= l -> T.(stage) l;
  approxO: approx n leR_refl = s;
  approxS l (Hl: n <= l) (HSl: n <= l.+1):
    bond (approx l.+1 HSl) = approx l Hl;
}.

Arguments approx {T n s} _ l Hl.
Arguments approxO {T n s} _.
Arguments approxS {T n s} _ l Hl HSl.

(** Destructors

    [this] reads the datum at the base level off the stage one level up,
    transporting it along the base and bonding coherences. *)

Definition this {T n s} (L: Limit T n s): T.(datum) n s :=
  rew [T.(datum) n]
    L.(approxS) n leR_refl (↑ leR_refl) • L.(approxO) in
  head (L.(approx) n.+1 (↑ leR_refl)).

(** Extending along an equality of stages moves the datum by transport. *)
Definition extendRew {T n} {s s': T.(stage) n} (e: s = s')
  (d: T.(datum) n s):
  extend s d = extend s' (rew [T.(datum) n] e in d) :=
  match e with eq_refl => eq_refl end.

(** The stage one level up is [s] extended by [this]: it is its own
    truncation extended by its own head ([extendHead]), and the two
    coherences move that statement onto [s]. *)
Definition approxEta {T n s} (L: Limit T n s):
  L.(approx) n.+1 (↑ leR_refl) = extend s (this L) :=
  eq_sym (T.(extendHead) n (L.(approx) n.+1 (↑ leR_refl)))
  • extendRew (L.(approxS) n leR_refl (↑ leR_refl) • L.(approxO))
      (head (L.(approx) n.+1 (↑ leR_refl))).

(** Truncating [approxEta] recovers the two coherences: composing it with
    [bondExtend] at the datum it produces gives back the bonding coherence
    followed by the base one. The triangle identity is what makes the two
    halves of [approxEta] cancel. *)

Lemma bondApproxEtaGen {T n} {s: T.(stage) n} (y: T.(stage) n.+1)
  (e: bond y = s):
  f_equal (fun t: T.(stage) n.+1 => bond t)
    (eq_sym (T.(extendHead) n y) • extendRew e (head y))
    • T.(bondExtend) n s (rew [T.(datum) n] e in head y)
  = e.
Proof.
  destruct e; cbn.
  rewrite <- eq_sym_f_equal.
  rewrite (T.(bondExtendHead) n y).
  now exact (eq_trans_sym_cancel_l _ eq_refl).
Qed.

Definition bondApproxEta {T n s} (L: Limit T n s):
  f_equal (fun t: T.(stage) n.+1 => bond t) (approxEta L)
    • T.(bondExtend) n s (this L)
  = L.(approxS) n leR_refl (↑ leR_refl) • L.(approxO) :=
  bondApproxEtaGen (L.(approx) n.+1 (↑ leR_refl))
    (L.(approxS) n leR_refl (↑ leR_refl) • L.(approxO)).

(** [next] reuses the family from level [n.+1] over the extended stage. *)
Definition next {T n s} (L: Limit T n s):
  Limit T n.+1 (extend s (this L)) := {|
  approx l Hl := L.(approx) l (↓ Hl);
  approxO := approxEta L;
  approxS l Hl HSl := L.(approxS) l (↓ Hl) (↓ HSl);
|}.

(** Finite unfoldings

    Iterating [this] and [next] gives a stage and its remaining limit.
    The resulting stage agrees with the stored approximation, and these
    paths respect the bonding equations. *)

Section FiniteUnfoldings.
Local Set Keyed Unification.

Fixpoint limitPack {T s} (m: nat) (L: Limit T 0 s):
  {t: T.(stage) m &T Limit T m t} :=
  match m with
  | 0 => (s; L)
  | m.+1 =>
      let p := limitPack m L in (extend p.1 (this p.2); next p.2)
  end.

Fixpoint limitPackApprox {T s} (m: nat) (L: Limit T 0 s) l:
  forall Hl: m <= l, (limitPack m L).2.(approx) l Hl = L.(approx) l leR_O :=
  match m return forall Hl: m <= l,
    (limitPack m L).2.(approx) l Hl = L.(approx) l leR_O with
  | 0 => fun _ => eq_refl
  | m.+1 => fun Hl => limitPackApprox m L l (↓ Hl)
  end.

Definition limitPackPath {T s} m (L: Limit T 0 s):
  (limitPack m L).1 = L.(approx) m leR_O :=
  eq_sym (limitPack m L).2.(approxO) • limitPackApprox m L m leR_refl.

Lemma limitPackApproxS {T s} m (L: Limit T 0 s) l
  (Hl: m <= l) (HSl: m <= l.+1):
  f_equal (@bond T l) (limitPackApprox m L l.+1 HSl) •
    L.(approxS) l leR_O leR_O =
  (limitPack m L).2.(approxS) l Hl HSl • limitPackApprox m L l Hl.
Proof.
  revert l Hl HSl; induction m; intros l Hl HSl.
  - cbn. now rewrite ?eq_trans_refl_l, ?eq_trans_refl_r.
  - exact (IHm l (↓ Hl) (↓ HSl)).
Qed.

Lemma limitPackPathS {T s} m (L: Limit T 0 s):
  f_equal (@bond T m) (limitPackPath m.+1 L) • L.(approxS) m leR_O leR_O =
  T.(bondExtend) m (limitPack m L).1 (this (limitPack m L).2) • limitPackPath m L.
Proof.
  unfold limitPackPath.
  change (limitPack m.+1 L).2.(approxO) with (approxEta (limitPack m L).2).
  change (limitPackApprox m.+1 L m.+1 leR_refl)
    with (limitPackApprox m L m.+1 (↓ leR_refl)).
  rewrite eq_trans_map_distr, <- eq_sym_map_distr, <- eq_trans_assoc.
  rewrite (limitPackApproxS m L m leR_refl (↓ leR_refl)).
  symmetry. apply eq_trans_shift_l.
  rewrite eq_trans_assoc, (bondApproxEta (limitPack m L).2), <- eq_trans_assoc.
  apply f_equal.
  now rewrite eq_trans_assoc, eq_trans_sym_inv_r, eq_trans_refl_l.
Qed.

End FiniteUnfoldings.

(** Building limits

    [ofChain] restricts a globally coherent family to the levels at or
    above [n]. If its coherence is pointwise [eq_refl] — as it is for
    families built by [mkApprox] on a chain whose [bondExtend] is
    [eq_refl] — then [this] and [next] of the result compute. *)

Definition ofChain {T} (A: forall l, T.(stage) l)
  (HA: forall l, bond (A l.+1) = A l) n: Limit T n (A n) := {|
  approx l _ := A l;
  approxO := eq_refl;
  approxS l _ _ := HA l;
|}.

Arguments ofChain {T} & A HA n.

Fixpoint mkApprox {T} (z: T.(stage) 0)
  (F: forall l (s: T.(stage) l), T.(datum) l s) l: T.(stage) l :=
  match l with
  | O => z
  | l.+1 => extend (mkApprox z F l) (F l (mkApprox z F l))
  end.

Definition ana {T} (z: T.(stage) 0)
  (F: forall l (s: T.(stage) l), T.(datum) l s): Limit T 0 z :=
  ofChain (mkApprox z F) (fun l => T.(bondExtend) l _ _) 0.

(** The datum of [ana] at the base is the one [F] produces there. *)
Definition thisAna {T} (z: T.(stage) 0)
  (F: forall l (s: T.(stage) l), T.(datum) l s): this (ana z F) = F 0 z :=
  T.(headExtend) 0 z (F 0 z).

Arguments ana {T} & z F.

(** Extensionality

    A limit is its family of stages plus two coherences, so an equality of
    limits over the same base is an equality of the families together with
    the two transported coherences. *)

Lemma limitEqIntroRaw {T n s} (L1 L2: Limit T n s)
  (e: L1.(approx) = L2.(approx))
  (eo: rew [fun a: forall l, n <= l -> T.(stage) l => a n leR_refl = s] e in
         L1.(approxO) = L2.(approxO))
  (es: forall l (Hl: n <= l) (HSl: n <= l.+1),
    rew [fun a: forall l, n <= l -> T.(stage) l =>
           bond (a l.+1 HSl) = a l Hl] e in
      L1.(approxS) l Hl HSl = L2.(approxS) l Hl HSl):
  L1 = L2.
Proof.
  destruct L1 as [a1 o1 c1], L2 as [a2 o2 c2]; cbn in e, eo, es |- *.
  revert eo es; destruct e; intros eo es; cbn in eo, es.
  assert (Hc: c1 = c2).
  { apply functional_extensionality_dep_good; intro l.
    apply spropFunext; intro Hl. apply spropFunext; intro HSl.
    exact (es l Hl HSl). }
  now destruct eo, Hc.
Qed.

(** Level [0] is where a canonical bound [leR_O] exists at every level, so
    the family of stages can be taken as a function of the level alone,
    and funext's computation rule applies to it. Above [0] the bound is not
    inhabited below the base level, and the family would have to be indexed
    by the offset instead. *)

Lemma limitEqIntro {T} {s: T.(stage) 0} (L1 L2: Limit T 0 s)
  (p: forall l, L1.(approx) l leR_O = L2.(approx) l leR_O)
  (pO: p 0 • L2.(approxO) = L1.(approxO))
  (pS: forall l,
    f_equal (fun t: T.(stage) l.+1 => bond t) (p l.+1)
      • L2.(approxS) l leR_O leR_O = L1.(approxS) l leR_O leR_O • p l):
  L1 = L2.
Proof.
  pose (q := functional_extensionality_dep_good
    (fun l => L1.(approx) l leR_O) (fun l => L2.(approx) l leR_O) p).
  pose (E := f_equal
    (fun (a: forall l, T.(stage) l) l (_: 0 <= l) => a l) q
    : L1.(approx) = L2.(approx)).
  assert (HP: forall l,
    f_equal (fun a: forall l, 0 <= l -> T.(stage) l => a l leR_O) E = p l).
  { intro l. unfold E.
    exact (eq_trans
      (f_equal_compose
        (fun (a: forall l, T.(stage) l) l (_: 0 <= l) => a l)
        (fun a: forall l, 0 <= l -> T.(stage) l => a l leR_O) q)
      (f_equal__functional_extensionality_dep_good
        (B := fun l => T.(stage) l) p l)). }
  assert (HS: forall l,
    f_equal
      (fun a: forall l, 0 <= l -> T.(stage) l => bond (a l.+1 leR_O)) E
    = f_equal (fun t: T.(stage) l.+1 => bond t) (p l.+1)).
  { intro l. unfold E.
    etransitivity.
    { exact (f_equal_compose
        (fun (a: forall l, T.(stage) l) l (_: 0 <= l) => a l)
        (fun a: forall l, 0 <= l -> T.(stage) l => bond (a l.+1 leR_O)) q). }
    etransitivity.
    { exact (eq_sym (f_equal_compose
        (fun a: forall l, T.(stage) l => a l.+1)
        (fun t: T.(stage) l.+1 => bond t) q)). }
    apply f_equal.
    exact (f_equal__functional_extensionality_dep_good
      (B := fun l => T.(stage) l) p l.+1). }
  unshelve eapply limitEqIntroRaw.
  - exact E.
  - rewrite (rew_between_const_r
      (fun a: forall l, 0 <= l -> T.(stage) l => a 0 leR_O) E).
    rewrite (HP 0).
    symmetry; now apply eq_trans_shift_l, pO.
  - intros l Hl HSl.
    rewrite (rew_between
      (fun a: forall l, 0 <= l -> T.(stage) l => bond (a l.+1 leR_O))
      (fun a: forall l, 0 <= l -> T.(stage) l => a l leR_O)).
    rewrite (HP l), (HS l).
    symmetry; now apply eq_trans_shift_l, pS.
Qed.

(** Equality from paths between finite unfoldings

    Two limits over the same base stage are equal as soon as their finite
    unfoldings [limitPack] are identified by paths commuting with the
    bonding maps. Conjugating these paths by [limitPackPath] gives the
    paths between stored stages that [limitEqIntro] asks for, and
    [limitPackPathS] turns their compatibility into its square. *)

Lemma conjSquare {A B} (f: A -> B) {u1 u2 v1 v2: A} {w1 w2 z1 z2: B}
  (b1: u1 = v1) (b2: u2 = v2) (p: u1 = u2)
  (a1: w1 = z1) (a2: w2 = z2) (q: w1 = w2)
  (β1: f u1 = w1) (β2: f u2 = w2) (σ1: f v1 = z1) (σ2: f v2 = z2)
  (H1: f_equal f b1 • σ1 = β1 • a1) (H2: f_equal f b2 • σ2 = β2 • a2)
  (Hp: f_equal f p • β2 = β1 • q):
  f_equal f (eq_sym b1 • (p • b2)) • σ2 = σ1 • (eq_sym a1 • (q • a2)).
Proof.
  destruct b1, b2, a1, a2, p; cbn in *.
  rewrite eq_trans_refl_l in H1, H2, Hp |- *.
  rewrite eq_trans_refl_l.
  now rewrite H1, H2, Hp.
Qed.

Lemma limitEqOfPackPaths {T} {s: T.(stage) 0} (L1 L2: Limit T 0 s)
  (p: forall m, (limitPack m L1).1 = (limitPack m L2).1)
  (p0: p 0 = eq_refl)
  (pS: forall m,
    f_equal (@bond T m) (p m.+1)
      • T.(bondExtend) m (limitPack m L2).1 (this (limitPack m L2).2)
    = T.(bondExtend) m (limitPack m L1).1 (this (limitPack m L1).2) • p m):
  L1 = L2.
Proof.
  unshelve eapply limitEqIntro.
  - exact (fun l => eq_sym (limitPackPath l L1) • (p l • limitPackPath l L2)).
  - cbv beta. rewrite p0, eq_trans_refl_l.
    change (limitPackPath 0 L1) with (eq_sym L1.(approxO)).
    change (limitPackPath 0 L2) with (eq_sym L2.(approxO)).
    rewrite eq_sym_involutive, <- eq_trans_assoc, eq_trans_sym_inv_l.
    now apply eq_trans_refl_r.
  - intro l.
    now exact (conjSquare (@bond T l)
      (limitPackPath l.+1 L1) (limitPackPath l.+1 L2) (p l.+1)
      (limitPackPath l L1) (limitPackPath l L2) (p l)
      _ _ _ _ (limitPackPathS l L1) (limitPackPathS l L2) (pS l)).
Qed.

(** Extending along an identification of both components *)

Definition extendCong {T m} {xA xB: T.(stage) m} (e: xA = xB)
  {dA: T.(datum) m xA} {dB: T.(datum) m xB}
  (h: rew [T.(datum) m] e in dA = dB): extend xA dA = extend xB dB :=
  match e as e0 in _ = x
    return forall d: T.(datum) m x,
      rew [T.(datum) m] e0 in dA = d -> extend xA dA = extend x d with
  | eq_refl => fun d h0 => f_equal (fun d0 => extend xA d0) h0
  end dB h.

(** Bonding an extended path gives back the path below. *)

Lemma extendCongBond {T m} {xA xB: T.(stage) m} (e: xA = xB)
  {dA: T.(datum) m xA} {dB: T.(datum) m xB}
  (h: rew [T.(datum) m] e in dA = dB):
  f_equal (@bond T m) (extendCong e h) • T.(bondExtend) m xB dB
  = T.(bondExtend) m xA dA • e.
Proof.
  destruct e, h; cbn.
  now apply eq_trans_refl_l.
Qed.

(** A chain of such paths, each extending the one below by a path between
    the data, can be produced by a fixpoint carrying an arbitrary state
    [S]: the step consumes the state at a level and returns the path
    between the data together with the state one level up. *)

Section PrefixPaths.
Context {T: Chain} {s: T.(stage) 0} (L1 L2: Limit T 0 s)
  (S: forall m, (limitPack m L1).1 = (limitPack m L2).1 -> Type)
  (s0: S 0 eq_refl)
  (step: forall m (e: (limitPack m L1).1 = (limitPack m L2).1), S m e ->
    { h: rew [T.(datum) m] e in this (limitPack m L1).2
         = this (limitPack m L2).2 &T
      S m.+1 (extendCong e h) }).

Fixpoint limitChain (m: nat):
  { e: (limitPack m L1).1 = (limitPack m L2).1 &T S m e } :=
  match m with
  | 0 => (eq_refl; s0)
  | m.+1 =>
      let c := limitChain m in
      let st := step m c.1 c.2 in
      (extendCong c.1 st.1; st.2)
  end.

Definition limitEqOfChain: L1 = L2 :=
  limitEqOfPackPaths L1 L2 (fun m => (limitChain m).1) eq_refl
    (fun m => extendCongBond (limitChain m).1
      (step m (limitChain m).1 (limitChain m).2).1).

End PrefixPaths.

(** Chains over positions

    The unfoldings [limitPack m L] are a recursion on [m], so at a variable
    level they are not convertible with a family of positions [Q] computed
    by another recursion, even when the two agree at every numeral. If
    [Q 0] is the limit itself and [QS] identifies each [Q m.+1] with the
    one-step unfolding of [Q m] — by [eq_refl] when [Q m] is [ofChain] of a
    family whose bonding coherence is [eq_refl] — the chain can be run over
    [Q]. The state passed to [limitEqOfChain] pairs an identification of
    the unfolding with [Q m] with a state [S] over [Q m]; each step
    eliminates the identification, so that [step] sees [Q m] in place of
    the unfolding, and carries [S] one level up along [QS]. *)

Section Positions.
Context {T: Chain} (Q: forall m, {t: T.(stage) m &T Limit T m t})
  (QS: forall m, Q m.+1 = (extend (Q m).1 (this (Q m).2); next (Q m).2))
  (L: Limit T 0 (Q 0).1)
  (S: forall m, (Q m).1 = (limitPack m L).1 -> Type)
  (s0: S 0 eq_refl)
  (step: forall m (e: (Q m).1 = (limitPack m L).1), S m e ->
    { h: rew [T.(datum) m] e in this (Q m).2 = this (limitPack m L).2 &T
      S m.+1 (rew <- [fun P: {t: T.(stage) m.+1 &T Limit T m.+1 t} =>
                        P.1 = (limitPack m.+1 L).1] QS m in
        (extendCong e h:
          (extend (Q m).1 (this (Q m).2); next (Q m).2).1 = _)) }).

Definition PositionState m (P: {t: T.(stage) m &T Limit T m t})
  (e: P.1 = (limitPack m L).1): Type :=
  { HP: Q m = P &T
    S m (rew <- [fun P: {t: T.(stage) m &T Limit T m t} =>
                   P.1 = (limitPack m L).1] HP in e) }.

Definition positionStep m (P: {t: T.(stage) m &T Limit T m t})
  (e: P.1 = (limitPack m L).1) (st: PositionState m P e):
  { h: rew [T.(datum) m] e in this P.2 = this (limitPack m L).2 &T
    PositionState m.+1 (extend P.1 (this P.2); next P.2) (extendCong e h) }.
Proof.
  destruct st as (HP, st); revert e st; destruct HP; intros e st.
  now exact ((step m e st).1; (QS m; (step m e st).2)).
Defined.

Definition limitEqOfPositions: (Q 0).2 = L :=
  limitEqOfChain (Q 0).2 L (fun m => PositionState m (limitPack m (Q 0).2))
    (eq_refl; s0) (fun m => positionStep m (limitPack m (Q 0).2)).

End Positions.

(** Bisimulation

    A bisimulation structure says what it means for two data over
    identified stages to correspond ([datumEqv]) and how such a
    correspondence yields an identification of them ([datumEq]). With
    proof irrelevance at the base stage, that generates a relation on
    stages at every level together with its conversion into an equality,
    the two by mutual recursion on the level. *)

Record Bisimulation (T: Chain) := {
  stageIrr: forall x y: T.(stage) 0, x = y;
  datumEqv m (sA sB: T.(stage) m) (e: sA = sB):
    T.(datum) m sA -> T.(datum) m sB -> Type;
  datumEq m (sA sB: T.(stage) m) (e: sA = sB)
    (dA: T.(datum) m sA) (dB: T.(datum) m sB):
    datumEqv m sA sB e dA dB -> rew [T.(datum) m] e in dA = dB;
}.

Arguments stageIrr {T} _ _ _.
Arguments datumEqv {T} _ m {sA sB} e _ _.
Arguments datumEq {T} _ m {sA sB} e {dA dB} _.

(** The relation at a level, mutually with its conversion to equality:
    at [0] it is trivial and the conversion is proof irrelevance; one level
    up it pairs a relation on the truncations with a correspondence of the
    heads over the equality that relation yields. *)

Record RelPack (T: Chain) (m: nat) := {
  RelDef: T.(stage) m -> T.(stage) m -> Type;
  relEqDef: forall sA sB, RelDef sA sB -> sA = sB;
}.

Arguments RelDef {T m} _ _ _.
Arguments relEqDef {T m} _ {sA sB} _.

Fixpoint relAt {T} (B: Bisimulation T) (m: nat): RelPack T m :=
  match m return RelPack T m with
  | 0 => Build_RelPack T 0 (fun _ _ => unit) (fun sA sB _ => B.(stageIrr) sA sB)
  | S m => let prev := relAt B m in
      Build_RelPack T m.+1
        (fun sA sB => { r: prev.(RelDef) (bond sA) (bond sB) &T
          B.(datumEqv) m (prev.(relEqDef) r) (head sA) (head sB) })
        (fun sA sB r =>
          rew [fun t => t = sB] T.(extendHead) m sA in
            (extendCong (prev.(relEqDef) r.1) (B.(datumEq) m _ r.2)
             • T.(extendHead) m sB))
  end.

Definition Rel {T} (B: Bisimulation T) (m: nat):
  T.(stage) m -> T.(stage) m -> Type := (relAt B m).(RelDef).

Definition relEq {T} (B: Bisimulation T) {m} {sA sB: T.(stage) m}
  (r: Rel B m sA sB): sA = sB := (relAt B m).(relEqDef) r.

(** Stepping the relation is left to the instance: [Rel] one level up
    mentions [bond] of the extended stage, which reduces to the stage below
    only when the chain's [bondExtend] is [eq_refl]. *)

(** * Sequential limits

    A tower of arbitrary bonding maps has no specified decomposition
    into a prefix and a datum. Its limit needs only a family of points
    and the paths relating successive points. *)

Set Universe Polymorphism.
Local Open Scope equiv_scope.

Definition SequentialLimit (X: nat -> Type) (r: forall n, X n.+1 -> X n): Type :=
  {x: forall n, X n &T forall n, r n (x n.+1) = x n}.

(** Equality of sequential-limit points follows from compatible
    pointwise paths. *)

Lemma sequentialLimitEq {X: nat -> Type} {r: forall n, X n.+1 -> X n}
  (c d: SequentialLimit X r) (p: forall n, c.1 n = d.1 n)
  (H: forall n, f_equal (r n) (p n.+1) • d.2 n = c.2 n • p n):
  c = d.
Proof.
  pose (E := functional_extensionality_dep_good c.1 d.1 p).
  assert (HP: forall n, f_equal (fun a: forall n, X n => a n) E = p n).
  { intro n. now apply f_equal__functional_extensionality_dep_good. }
  assert (HS: forall n,
    f_equal (fun a: forall n, X n => r n (a n.+1)) E
      = f_equal (r n) (p n.+1)).
  { intro n. rewrite <- (f_equal_compose
      (fun a: forall n, X n => a n.+1) (r n) E).
    now rewrite HP. }
  refine (= E; _).
  apply functional_extensionality_dep_good; intro n.
  rewrite <- (@map_subst_app nat (forall n, X n) c.1 d.1 n E
    (fun n (a: forall n, X n) => r n (a n.+1) = a n) c.2).
  rewrite (rew_between
    (fun a: forall n, X n => r n (a n.+1))
    (fun a: forall n, X n => a n)), HS, HP.
  symmetry. now apply eq_trans_shift_l, H.
Defined.

(** A commuting square at every bond transports the coherence paths.
    No truncation assumption on the stages is needed. *)

Definition sequentialLimitEquiv {X Y: nat -> Type}
  (r: forall n, X n.+1 -> X n) (s: forall n, Y n.+1 -> Y n)
  (e: forall n, X n ≃ Y n)
  (comm: forall n x, e n (r n x) = s n (e n.+1 x)):
  SequentialLimit X r ≃ SequentialLimit Y s.
Proof.
  unfold SequentialLimit. refine (sigTEquiv (piEquiv e) _).
  intro x. apply piEquiv; intro n.
  refine ((eqvInjEquiv (e n))⁻¹ ⨟ᵉ _).
  now exact (rewEquiv (fun y: Y n => y = e n (x n)) (comm n (x n.+1))).
Defined.

(** The limit of a dependent family over a fixed base point, with
    compatibility expressed using its base paths. *)

Definition SequentialLimitFiber {X: nat -> Type} (P: forall n, X n -> Type)
  (r: forall n, X n.+1 -> X n)
  (s: forall n x, P n.+1 x -> P n (r n x)) (cx: SequentialLimit X r): Type :=
  SequentialLimit (fun n => P n (cx.1 n))
    (fun n p => rew [P n] (cx.2 n) in s n (cx.1 n.+1) p).

(** Splitting a sequential limit of dependent pairs into a base limit
    and the corresponding fibre limit. *)

Definition sequentialLimitSigmaEquiv {X: nat -> Type} {P: forall n, X n -> Type}
  (r: forall n, X n.+1 -> X n)
  (s: forall n x, P n.+1 x -> P n (r n x)):
  SequentialLimit (fun n => {x: X n &T P n x})
    (fun n z => (r n z.1; s n z.1 z.2))
    ≃ {cx: SequentialLimit X r &T SequentialLimitFiber P r s cx}.
Proof.
  unfold SequentialLimitFiber, SequentialLimit.
  refine ((sigTEquivFst
    (B := fun z: forall n, {x: X n &T P n x} =>
      forall n, (r n (z n.+1).1; s n (z n.+1).1 (z n.+1).2) = z n)
    (@sigTPiEquiv nat X P))⁻¹ ⨟ᵉ _).
  refine (sigTEquivSnd
    (fun z: {x: forall n, X n &T forall n, P n (x n)} => piEquiv
      (fun n => sigTPathEquiv
        (r n (z.1 n.+1); s n (z.1 n.+1) (z.2 n.+1))
        (z.1 n; z.2 n))) ⨟ᵉ _).
  refine (sigTEquivSnd
    (fun z: {x: forall n, X n &T forall n, P n (x n)} =>
      (@sigTPiEquiv nat
        (fun n => r n (z.1 n.+1) = z.1 n)
        (fun n p => rew [P n] p in s n (z.1 n.+1) (z.2 n.+1) = z.2 n))⁻¹) ⨟ᵉ _).
  now exact (qinvEquiv
    (fun z => ((z.1.1; z.2.1); (z.1.2; z.2.2)))
    (fun z => ((z.1.1; z.2.1); (z.1.2; z.2.2)))
    (fun _ => eq_refl) (fun _ => eq_refl)).
Defined.

Unset Universe Minimization ToSet.

(** Forgetting the initial path loses no information when the first
    stage is contractible. Its contraction restores the path, and
    [contrUIP] identifies the restored path with the original one. *)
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

(** * Finite rows

    The slot [P n x] depends on a prefix [x] of length [n.+1].
    Dropping the newest entry restricts a row along the base bond. *)
Module Rows.

Section DependentRows.
Context {X : nat -> Type} (r : forall n, X n.+1 -> X n)
  (P : forall n, X n.+1 -> Type).

Fixpoint Row n : X n -> Type :=
  match n as k return X k -> Type with
  | 0 => fun _ => unit
  | k.+1 => fun x => {_: Row k (r k x) &T P k x}
  end.

Definition drop n (x : X n.+1) (y : Row n.+1 x) : Row n (r n x) := y.1.

(** Extending a path of prefixes by the same last entry gives
    a path one stage up, with the required square over the bond. *)
Local Definition rowStep {Y : Type} (R : Y -> Type) {B : Type} {x y : Y}
  (e : x = y) (a : R y) (b : {_: R x &T B}) {z : R y}
  (q : rew [R] e in b.1 = z) (p : a = z) :
  { h : (rew <- [R] e in a; b.2) = b &T
    f_equal (fun t : {_: R x &T B} => rew [R] e in t.1) h • q =
    rew_opp_r R e a • p }.
Proof.
  destruct e, b as [d w]. cbn in *. destruct q.
  refine (f_equal (fun t => (t; w)) p; _). now destruct p.
Defined.

Section Along.
Variable c : SequentialLimit X r.

Definition At n := P n (c.1 n.+1).

(** Transport the preceding row back along the base path before
    appending the new entry. Reading the last entry therefore
    computes even when the path is a variable. *)
Local Fixpoint packRow (f : forall n, At n) n : Row n (c.1 n) :=
  match n as k return Row k (c.1 k) with
  | 0 => tt
  | k.+1 => (rew <- [Row k] c.2 k in packRow f k; f k)
  end.

Local Abbreviation RowsOver := (SequentialLimitFiber Row r drop c).

Local Definition packRows (f : forall n, At n) : RowsOver :=
  (packRow f; fun n => rew_opp_r (Row n) (c.2 n) (packRow f n)).

Local Definition lastEntries (z : RowsOver) : forall n, At n := fun n => (z.1 n.+1).2.

Local Fixpoint recoverRow (z : RowsOver) n : packRow (lastEntries z) n = z.1 n.
Proof.
  destruct n as [|n].
  - now destruct (z.1 0).
  - now exact (rowStep (Row n) (c.2 n) _ (z.1 n.+1) (z.2 n) (recoverRow z n)).1.
Defined.

(** One inverse law holds by projection. For the other, [rowStep]
    simultaneously builds the path used by [recoverRow] and the
    square required by [sequentialLimitEq]. *)
Definition rowLimit : (forall n, At n) ≃ RowsOver.
Proof.
  refine (qinvEquiv packRows lastEntries (fun _ => eq_refl) _).
  intro z. unshelve refine (@sequentialLimitEq (fun n => Row n (c.1 n))
    (fun n y => rew [Row n] c.2 n in drop n _ y) _ _ _ _).
  - now exact (recoverRow z).
  - intro n. now exact (rowStep (Row n) (c.2 n) _ (z.1 n.+1) (z.2 n) (recoverRow z n)).2.
Defined.
End Along.

End DependentRows.

(** A constant entry type gives ordinary finite sequences. *)
Definition Values (U : Type) := Row (X := fun _ => unit)
  (fun _ _ => tt) (fun _ _ => U).

Definition values (U : Type) n := Values U n tt.

Definition shorten (U : Type) n (x : values U n.+1) : values U n := x.1.

Definition valueLimit (U : Type) :
  (nat -> U) ≃ SequentialLimit (values U) (shorten U) :=
  rowLimit (X := fun _ => unit) (fun _ _ => tt) (fun _ _ => U)
    ((fun _ => tt); fun _ => eq_refl).

(** Appending one dependent row commutes with forming the limit. *)
Definition appendRow {X : nat -> Type} {r : forall n, X n.+1 -> X n}
  {A : Type} (e : A ≃ SequentialLimit X r) (P : forall n, X n.+1 -> Type)
  (B : A -> Type) (f : forall a, B a ≃ (forall n, P n ((e a).1 n.+1))) :
  {a : A &T B a}
    ≃ SequentialLimit (fun n => {x : X n &T Row r P n x})
      (fun n t => (r n t.1; t.2.1)) :=
  sigTEquiv (B' := fun c => forall n, At r P c n) e f
    ⨟ᵉ (sigTEquivSnd (rowLimit r P)
      ⨟ᵉ (sequentialLimitSigmaEquiv (P := Row r P) r (drop r P))⁻¹).

End Rows.
