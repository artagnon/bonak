(** The correspondence for ν-sets. The finite comparison uses the two
    preceding levels. Composing with the face presentation of the shape
    category identifies the indexed type with the type of presheaves. *)

Set Warnings "-notation-overridden".
From Bonak.Lib Require Import Nat Equiv Univalence.
From Bonak.νSet Require Import Layer νSet.
From Bonak.Equiv Require Import IndexedPresentation.
From Bonak.Presheaf Require Import Presentation Correspondence.

Local Open Scope equiv_scope.

Module CorrespondenceOn (A : LayerSig) (S : νSetSig A).
Module Export Core := S.
Module Comparison := IndexedPresentation A S.

Definition presheafνSetsEquiv : νSetPresentation A.arity ≃ νSets :=
  Comparison.presheafνSetsEquiv.
Definition presheafEqνSets : νSetPresentation A.arity = νSets :=
  ua presheafνSetsEquiv.

Definition νSetsEquivFunctor :=
  Comparison.indexedPresentationEquiv ⨟ᵉ pshEquivFunctor A.arity.
Definition νSetsEqFunctor := ua νSetsEquivFunctor.
End CorrespondenceOn.

Module Correspondence (A : LayerSig).
Module Base := νSet.νSet A.
Include CorrespondenceOn A Base.
End Correspondence.

Module CorrespondenceSimplicial := CorrespondenceOn SimplicialLayer νSetSimplicial.
Module CorrespondenceCubical := CorrespondenceOn CubicalLayer νSetCubical.
