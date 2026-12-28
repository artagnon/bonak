(** The indexed and presheaf presentations of sets with degeneracies.
    Over a fixed ν-set prefix, each new layer extends two rows, the
    degeneracy operations and their laws. The comparison preserves
    truncation by construction. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT HSet Limit Equiv Univalence Rows SequentialLimit.
From Bonak.νSet Require Import Layer νSet νDgnSet.
From Bonak.Equiv Require Import Window.
From Bonak.Equiv.Dgn Require Import Window Boundary Layers.
From Bonak.Presheaf Require Import Presentation.
From Bonak.Presheaf.Dgn Require Import Correspondence.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

(** Interchange the last column with the split into operations and laws.
    The new law depends on both old and new operations. *)
Local Definition interchange {X : Type} (P : X -> Type) (Y : Type) (Q : X -> Y -> Type) :
  {u : {x : X &T P x} &T {y : Y &T Q u.1 y}}
    ≃ {v : {_: X &T Y} &T {_: P v.1 &T Q v.1 v.2}} :=
  qinvEquiv (fun z => ((z.1.1; z.2.1); (z.1.2; z.2.2)))
    (fun z => ((z.1.1; z.2.1); (z.1.2; z.2.2))) (fun _ => eq_refl) (fun _ => eq_refl).

Module CorrespondenceOn (A : LayerSig) (S : νDgnSetSig A).
Module Export Core := S.
Module L := Layers.Layers A S.
Import A L L.B L.B.Sets.

Definition Decoration n (t : Table n) :=
  {r : DegRow arity n t &T LawRow arity n (t; r)}.

Definition extendRows n (t : Table n.+1) :
  {u : Decoration n (dropSwaps arity n t) &T DegEntry arity n t u.1}
    ≃ Decoration n.+1 t :=
  interchange (fun r => LawRow arity n (dropSwaps arity n t; r))
    (DegSlot arity n t) (fun r d => LawSlot arity n (t; (r; d))).

Definition law n (X : Prefix n.+1) (R : History n.+1 X) :
  LawSlot arity n (table n.+1 X; operations n.+1 X R).
Proof.
  destruct n as [|n].
  - now exact tt.
  - now exact (legal n X R.1 R.2).
Defined.

Fixpoint witnesses n : forall (X : Prefix n) (R : History n X),
  LawRow arity n (table n X; operations n X R).
Proof.
  destruct n as [|n]; intros X R.
  - now exact tt.
  - now exact (witnesses n X.1 R.1; law n X R).
Defined.

Definition decorate n (X : Prefix n) (R : History n X) : Decoration n (table n X) :=
  (operations n X R; witnesses n X R).

Definition entry n (X : Prefix n.+1) (R : History n X.1) :
  (νDgnSetAt n).(dgnStepType) X.1 R X.2
    ≃ DegEntry arity n (table n.+1 X) (operations n X.1 R).
Proof.
  refine {|eqvFun := fun u => (newMap n X (R; u); law n X (R; u))|}.
  destruct n as [|n].
  - unshelve refine (Build_IsEquiv _ _ _ (fun _ => tt) _ (fun _ => tt) _).
    + now intros [].
    + now intros [[] []].
  - now exact (layerEquiv n X R).(eqvIsEquiv).
Defined.

Fixpoint decorationEquiv n : forall X : Prefix n, IsEquiv (decorate n X).
Proof.
  destruct n as [|n]; intro X.
  - unshelve refine (Build_IsEquiv _ _ _ (fun _ => tt) _ (fun _ => tt) _).
    + now intros [].
    + now intros [[] []].
  - pose (e := {|eqvFun := decorate n X.1; eqvIsEquiv := decorationEquiv n X.1|}).
    now exact (sigTEquiv (B' := fun t => DegEntry arity n (table n.+1 X) t.1) e (entry n X)
      ⨟ᵉ extendRows n (table n.+1 X)).(eqvIsEquiv).
Defined.

Definition comparison n : DgnPrefix n ≃ Full arity n.
Proof.
  refine (sigTEquiv (B' := Decoration n)
    {|eqvFun := table n; eqvIsEquiv := finite n|}
    (fun X => {|eqvFun := decorate n X; eqvIsEquiv := decorationEquiv n X|}) ⨟ᵉ _).
  now exact (qinvEquiv (fun z => ((z.1; z.2.1); z.2.2))
    (fun z => (z.1.1; (z.1.2; z.2))) (fun _ => eq_refl) (fun _ => eq_refl)).
Defined.

Definition νDgnSetsPresheafEquiv : νDgnSets ≃ νDgnSetPresentation arity.
Proof.
  unshelve refine (limitEquiv (T := dgnChain) (tt; tt) ((tt; tt); _)
    ⨟ᵉ (sequentialLimitEquiv (fun n => @dgnBond n) (dropFull arity)
      comparison (fun _ _ => eq_refl) ⨟ᵉ (dgnRows arity)⁻¹)).
  now intros [[] []].
Defined.

Definition νDgnSetsEqPresheaf : νDgnSets = νDgnSetPresentation arity :=
  ua νDgnSetsPresheafEquiv.

Definition νDgnSetsEquivFunctor := νDgnSetsPresheafEquiv ⨟ᵉ pshDgnEquivFunctor arity.
Definition νDgnSetsEqFunctor := ua νDgnSetsEquivFunctor.
End CorrespondenceOn.

Module Correspondence (A : LayerSig).
Module Base := νDgnSet.νDgnSet A.
Include CorrespondenceOn A Base.
End Correspondence.

Module CorrespondenceSimplicial := CorrespondenceOn SimplicialLayer νDgnSetSimplicial.
Module CorrespondenceCubical := CorrespondenceOn CubicalLayer νDgnSetCubical.
