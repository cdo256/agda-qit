{-# OPTIONS --allow-unsolved-metas --type-in-type #-}

open import QIT.Prelude hiding (ℓD)
open import QIT.Prop
open import QIT.Setoid
open import QIT.Category.Base hiding (_[_≈_]; _[_,_]; _[_∘_])
open import QIT.Category.Preorder
open import QIT.Container.Base
open import QIT.Function.Base
open import QIT.Functor.Base
open import QIT.Algebra.Base
open import QIT.Plump.Algebra
import QIT.QW.Algebra as QWAlg
open import QIT.QW.Signature
open import QIT.Relation.SetQuotient
open import QIT.Setoid.Quotient

module QIT.QW.Initiality.FromCocontinuity
  ⦃ pathElim* : PathElim ⦄
  ⦃ a!c* : A!C ⦄
  ⦃ funExt* : FunExt ⦄
  ⦃ propExt* : PropExt ⦄
  ⦃ sq* : SetQuotients ⦄
  {ℓS ℓP ℓE ℓV}
  (sig : Sig ℓS ℓP ℓE ℓV)
  (Zᴬ : PlumpAlgebra (sig .Sig.S) (sig .Sig.P))
  where

open Sig sig

private
  ℓD = ℓS ⊔ ℓP
  ℓD' = ℓS ⊔ ℓP ⊔ ℓE ⊔ ℓV

open import QIT.QW.Stage.DepthBounded sig Zᴬ
open import QIT.QW.Stage.DepthBounded.Diagram sig Zᴬ
open import QIT.SimpleDiagram ≤wp
open import QIT.Container.StrictFunctor S P (ℓS ⊔ ℓP ⊔ ℓE ⊔ ℓV)
open import QIT.Colimit ≤wp (ℓD ⊔ ℓD')

module F = Functor F

-- Cocontinuity supplies the algebra structure and its initiality proof for
-- the quotient W-type represented by the colimit of the stages.
fromCocontinuity : (cocont : FD*/ ≅ˢ F.ob D*/)
                  → QWAlg.Record sig
fromCocontinuity cocont = record
  { Xα = record
    { alg = mkAlg Q Qsup
    ; sat = {!!} }
  ; initial = {!!} }
  where
  open _≅ˢ_ cocont
  Q : Set _
  Q = D*/
  Qsup : F.ob Q → Q
  Qsup (s , f) = {!!}
    where
    a : FD*/
    a = from (s , f)
