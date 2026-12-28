(** The indexed and face presentations of sets with degeneracies.
    Over a fixed ν-set prefix, each new layer extends two rows, the
    degeneracy operations and their laws. The comparison preserves
    truncation by construction. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Tactics SigT HSet Limit Equiv Univalence.
From Bonak.νSet Require Import Layer νSet νDgnSet.
From Bonak.Equiv.Dgn Require Import PrescribedFaces LayerEquiv.
From Bonak.Presheaf Require Import Presentation PresentationPrefixes.
From Bonak.Presheaf.Dgn Require Import Correspondence.

Local Open Scope equiv_scope.
Set Primitive Projections.
Set Printing Projections.
Set Keyed Unification.

Module CorrespondenceOn (A : LayerSig) (S : νDgnSetSig A).
Module Export Core := S.
Module L := LayerEquiv A S.
Import A L L.B L.B.Sets.

Definition newDgnLaws n (X : Prefix n.+1) (R : History n.+1 X) :
  DgnLawSlot arity n (prefixToPresentation n.+1 X; dgnRow n.+1 X R).
Proof.
  destruct n as [|n].
  - now exact tt.
  - now exact (insertLaws n X R.1 R.2).
Defined.

Fixpoint dgnLawRow n : forall (X : Prefix n) (R : History n X),
  DgnLawRow arity n (prefixToPresentation n X; dgnRow n X R).
Proof.
  destruct n as [|n]; intros X R.
  - now exact tt.
  - now exact (dgnLawRow n X.1 R.1; newDgnLaws n X R).
Defined.

Definition historyToDgnStructure n (X : Prefix n) (R : History n X) :
  DgnStructurePrefix arity n (prefixToPresentation n X) :=
  (dgnRow n X R; dgnLawRow n X R).

Definition dgnExtensionEquiv n (X : Prefix n.+1) (R : History n X.1) :
  (νDgnSetAt n).(dgnStepType) X.1 R X.2
    ≃ DgnStructureExtension arity n (prefixToPresentation n.+1 X) (dgnRow n X.1 R).
Proof.
  refine {|eqvFun := fun u => (newMap n X (R; u); newDgnLaws n X (R; u))|}.
  destruct n as [|n].
  - unshelve refine (Build_IsEquiv _ _ _ (fun _ => tt) _ (fun _ => tt) _).
    + now intros [].
    + now intros [[] []].
  - now exact (layerEquiv n X R).(eqvIsEquiv).
Defined.

Fixpoint historyToDgnStructureIsEquiv n :
  forall X : Prefix n, IsEquiv (historyToDgnStructure n X).
Proof.
  destruct n as [|n]; intro X.
  - unshelve refine (Build_IsEquiv _ _ _ (fun _ => tt) _ (fun _ => tt) _).
    + now intros [].
    + now intros [[] []].
  - pose (e := {|eqvFun := historyToDgnStructure n X.1;
                 eqvIsEquiv := historyToDgnStructureIsEquiv n X.1|}).
    pose (P := prefixToPresentation n.+1 X).
    now exact (sigTEquiv (B' := fun t => DgnStructureExtension arity n P t.1)
      e (dgnExtensionEquiv n X) ⨟ᵉ dgnStructureStepEquiv arity n P).(eqvIsEquiv).
Defined.

(** First compare the ordinary prefixes. Over each such prefix,
    the induction on histories gives the degeneracy maps and their
    laws. Regrouping the rows leaves the ordinary comparison as the
    first projection of the first component, by computation. *)
Definition dgnPrefixPresentationEquiv n :
  DgnPrefix n ≃ DgnPresentationPrefix arity n.
Proof.
  refine (sigTEquiv (B' := DgnStructurePrefix arity n)
    (prefixPresentationEquiv n)
    (fun X => {|eqvFun := historyToDgnStructure n X;
                eqvIsEquiv := historyToDgnStructureIsEquiv n X|}) ⨟ᵉ _).
  now exact (qinvEquiv (fun z => ((z.1; z.2.1); z.2.2))
    (fun z => (z.1.1; (z.1.2; z.2))) (fun _ => eq_refl) (fun _ => eq_refl)).
Defined.

Definition νDgnSetsPresheafEquiv : νDgnSets ≃ νDgnSetPresentation arity.
Proof.
  unshelve refine (limitEquiv (T := dgnChain) (tt; tt) ((tt; tt); _)
    ⨟ᵉ (sequentialLimitEquiv (fun n => @dgnBond n) (dropDgnPresentation arity)
          dgnPrefixPresentationEquiv (fun _ _ => eq_refl)
        ⨟ᵉ (dgnPresentationLimitEquiv arity)⁻¹)).
  now intros [[] []].
Defined.

Definition νDgnSetsEqPresheaf : νDgnSets = νDgnSetPresentation arity :=
  ua νDgnSetsPresheafEquiv.

Definition νDgnSetsEquivFunctor :=
  νDgnSetsPresheafEquiv ⨟ᵉ pshDgnEquivFunctor arity.
Definition νDgnSetsEqFunctor := ua νDgnSetsEquivFunctor.
End CorrespondenceOn.

Module Correspondence (A : LayerSig).
Module Base := νDgnSet.νDgnSet A.
Include CorrespondenceOn A Base.
End Correspondence.

Module CorrespondenceSimplicial := CorrespondenceOn SimplicialLayer νDgnSetSimplicial.
Module CorrespondenceCubical := CorrespondenceOn CubicalLayer νDgnSetCubical.
