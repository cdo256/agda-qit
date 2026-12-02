open import QIT.Prelude

module QIT.Examples.ConTy.MutualToMutualWT
  ⦃ pathElim* : PathElim ⦄
  ⦃ propExt* : PropExt ⦄
  ⦃ funExt* : FunExt ⦄
  where

open PropExt propExt*
open FunExt funExt*

import QIT.Examples.ConTy.MutualProjection as M
import QIT.Examples.ConTy.MutualWeaklyTagged as W

open import QIT.Prelude
open import QIT.Prop
open import QIT.Logic
open import QIT.Types
open import QIT.Maybe using (Maybe)
open import QIT.Category.Morphism
open import QIT.Category.Initial
open import QIT.Relation.Subset
open import QIT.Function.Base
open import QIT.Functor.Base
open import QIT.Category.Base
open import QIT.PropLiftMonad

module G₀ {ℓA} (da : M.Algebra ℓA) where
  open ≡
  open ≡.≡-Reasoning
  module MA = M.Algebra da
  data Atom : Set ℓA where
    con : MA.Con → Atom
    ty : MA.Ty → Atom
    k̂ : Atom
    ĉ : Atom
    t̂ : Atom

  mkCT≈ : {P Q : Prop ℓP} {f : P → Atom} {g : Q → Atom}
      → (p→q : P → Q) (q→p : Q → P) (f≡g : ∀ p q → f p ≡ g q)
      → (P ⊢ f) ≈ (Q ⊢ g)
  mkCT≈ p→q q→p f≡g = ∧i ∧i p→q , q→p , f≡g

  mkCT≡ : {P Q : Prop ℓP} {f : P → Atom} {g : Q → Atom}
      → (p→q : P → Q) (q→p : Q → P) (f≡g : ∀ p q → f p ≡ g q)
      → (P ⊢ f) ≡ (Q ⊢ g)
  mkCT≡ p→q q→p f≡g = ≈→≡ (∧i ∧i p→q , q→p , f≡g)

  CT = PropLift ℓA Atom

  kʰ : CT
  kʰ = return k̂
  cʰ : CT
  cʰ = return ĉ
  tʰ : CT
  tʰ = return t̂

  module EncodeAtom where
    Code : Atom → Atom → Prop ℓA
    Code (con γ) (con δ) = γ ≡ δ
    Code (ty a) (ty b) = a ≡ b
    Code k̂ k̂ = ⊤*
    Code ĉ ĉ = ⊤*
    Code t̂ t̂ = ⊤*
    {-# CATCHALL #-}
    Code _ _ = ⊥*

    reflCode : (x : Atom) → Code x x
    reflCode (con γ) = ≡.refl
    reflCode (ty a) = ≡.refl
    reflCode k̂ = tt*
    reflCode ĉ = tt*
    reflCode t̂ = tt*

    encode : ∀ {x y} → x ≡ y → Code x y
    encode {x} refl = reflCode x

    decode : ∀ {x y} → Code x y → x ≡ y
    decode {con γ} {con δ} p = ≡.cong con p
    decode {ty a} {ty b} ( q) = ≡.cong ty q
    decode {k̂} {k̂} p = refl
    decode {ĉ} {ĉ} p = refl
    decode {t̂} {t̂} p = refl

    k̂≢ĉ : k̂ ≢ ĉ
    k̂≢ĉ p = ⊥e* (encode p)

    k̂≢t̂ : k̂ ≢ t̂
    k̂≢t̂ p = ⊥e* (encode p)

    ĉ≢t̂ : ĉ ≢ t̂
    ĉ≢t̂ p = ⊥e* (encode p)

  open EncodeAtom public

  kʰ≢cʰ : kʰ ≢ cʰ
  kʰ≢cʰ p = k̂≢ĉ (return-inj p)

  kʰ≢tʰ : kʰ ≢ tʰ
  kʰ≢tʰ p = k̂≢t̂ (return-inj p)

  cʰ≢tʰ : cʰ ≢ tʰ
  cʰ≢tʰ p = ĉ≢t̂ (return-inj p)

  [_]₀ : Atom → Atom
  [ con γ ]₀ = ĉ
  [ ty a ]₀ = t̂
  [ k̂ ]₀ = k̂
  [ ĉ ]₀ = k̂
  [ t̂ ]₀ = k̂

  ty₁₀ : ∀ a → [ a ]₀ ≡ t̂ → Atom
  ty₁₀ (ty a) ka = con (MA.ty₁ a)

  [k̂]₀≡k̂ : [ k̂ ]₀ ≡ k̂
  [k̂]₀≡k̂ = refl

  [_] : CT → CT
  [_] = map [_]₀

  obsStr : W.ObservableStr (lsuc ℓA)
  obsStr = record
    { CT = CT
    ; [_] = [_]
    ; ĉ = cʰ
    ; t̂ = tʰ
    }

  ty₁ : CT → CT
  ty₁ a* =
    a* >>= λ a →
    assume ([ a ]₀ ≡ t̂) λ ka →
    return (ty₁₀ a ka)

  con-inj : ∀ {γ δ} → con γ ≡ con δ → γ ≡ δ
  con-inj refl = refl

  ty-inj : ∀ {a b : MA.Ty} → ty a ≡ ty b → a ≡ b
  ty-inj refl = refl

  []₀≡ĉ→con : ∀ {x}
    → [ x ]₀ ≡ ĉ
    → ΣP MA.Con λ γ
    → x ≡ con γ
  []₀≡ĉ→con {con γ} p = γ , refl

  []₀≡t̂→ty : ∀ {x}
    → [ x ]₀ ≡ t̂
    → ΣP MA.Ty λ a
    → x ≡ ty a
  []₀≡t̂→ty {ty a} p = a , refl

  ConΣ₀ = ΣP Atom λ γ → [ γ ]₀ ≡ ĉ
  ConΣ₀→Con : ConΣ₀ → MA.Con
  ConΣ₀→Con (con γ , kγ) = γ
  Con→ConΣ₀ : MA.Con → ConΣ₀
  Con→ConΣ₀ γ = (con γ , refl)
  TyΣ₀ : Set ℓA
  TyΣ₀ = ΣP Atom λ a → [ a ]₀ ≡ t̂
  TyΣ₀→Ty : TyΣ₀ → MA.Ty
  TyΣ₀→Ty (ty a , ka) = a
  Ty→TyΣ₀ : MA.Ty → TyΣ₀
  Ty→TyΣ₀ a = ty a , refl

  ConΣ₀≅Con : ConΣ₀ ≅ˢ MA.Con
  ConΣ₀≅Con = record
    { to = ConΣ₀→Con
    ; from = Con→ConΣ₀
    ; rinv = λ {(con γ , refl) → refl}
    ; linv = λ γ → refl }

  []⁻ : ∀ x* → [ x* ] ↓ → x* ↓
  []⁻ x* [x]↓ = [x]↓ .∧e₂

  ty₁⁻ : ∀ x* → ty₁ x* ↓ → x* ↓
  ty₁⁻ x* ty↓ = ty↓ .∧e₁

  con⁻
    : ∀ {x}
    → [ x ]₀ ≡ ĉ
    → ΣP MA.Con λ γ
    → x ≡ con γ
  con⁻ {con γ} p = γ , refl

  ty⁻
    : ∀ {x}
    → [ x ]₀ ≡ t̂
    → ΣP MA.Ty λ a
    → x ≡ ty a
  ty⁻ {ty a} p = a , refl

  []≡cʰ→return
    : ∀ {x*}
    → [ x* ] ≡ cʰ
    → ΣP MA.Con λ γ
    → x* ≡ return (con γ)
  []≡cʰ→return {x*} p = γ , x*≡returnγ
    module []≡cʰ→return where
    p≈ : [ x* ] ≈ cʰ
    p≈ = ≡→≈ p
    x↓ : x* ↓
    x↓ = p≈ .∧e₁ .∧e₂ tt* .∧e₂
    x : Atom
    x = x* ! x↓
    kx : [ x ]₀ ≡ ĉ
    kx = p≈ .∧e₂ (∧i tt* , x↓) tt*
    γ : MA.Con
    γ = []₀≡ĉ→con kx .fst
    x≡conγ : x ≡ con γ
    x≡conγ = []₀≡ĉ→con kx .snd
    x*≡returnγ : x* ≡ return (con γ)
    x*≡returnγ = mk≡↓ x↓ tt* x≡conγ

  []≡cʰ→Con
    : ∀ x*
    → (p : [ x* ] ≡ cʰ)
    → MA.Con
  []≡cʰ→Con x* p = []≡cʰ→return {x*} p .fst

  []≡cʰ-beta
    : ∀ x*
    → (p : [ x* ] ≡ cʰ)
    → x* ≡ return (con ([]≡cʰ→Con x* p))
  []≡cʰ-beta x* p = []≡cʰ→return p .snd

  []≡tʰ→return
    : ∀ {x*}
    → [ x* ] ≡ tʰ
    → ΣP MA.Ty λ a
    → x* ≡ return (ty a)
  []≡tʰ→return {x*} p = a , x*≡return
    module []≡tʰ→return where
    p≈ : [ x* ] ≈ tʰ
    p≈ = ≡→≈ p
    x↓ : x* ↓
    x↓ = p≈ .∧e₁ .∧e₂ tt* .∧e₂
    x : Atom
    x = x* ! x↓
    kx : [ x ]₀ ≡ t̂
    kx = p≈ .∧e₂ (∧i tt* , x↓) tt*
    a : MA.Ty
    a = []₀≡t̂→ty kx .fst
    x≡ty : x ≡ ty a
    x≡ty = []₀≡t̂→ty kx .snd
    x*≡return : x* ≡ return (ty a)
    x*≡return = mk≡↓ x↓ tt* x≡ty

  []≡tʰ→Ty
    : ∀ x*
    → (p : [ x* ] ≡ tʰ)
    → MA.Ty
  []≡tʰ→Ty x* p = []≡tʰ→return {x*} p .fst

  []≡tʰ-beta
    : ∀ x*
    → (p : [ x* ] ≡ tʰ)
    → x* ≡ return (ty ([]≡tʰ→Ty x* p))
  []≡tʰ-beta x* p = []≡tʰ→return p .snd

  kty₁ : ∀ a* → [ a* ] ≡ tʰ → [ ty₁ a* ] ≡ cʰ
  kty₁ a* ka = mk≡↓ [ty₁a]↓ tt* val≡
    where
    a↓ : a* ↓
    a↓ = []⁻ a* (transp↓⁻ ka tt*)
    w : ΣP MA.Ty λ a → a* ≡ return (ty a)
    w = []≡tʰ→return ka
    ty↓ : ty₁ a* ↓
    ty↓ = ∧i a↓ , (∧i (transp!⁻ ka tt*) , tt*)
    [ty₁a]↓ : [ ty₁ a* ] ↓
    [ty₁a]↓ = ∧i tt* , ty↓
    q : ty₁ (return (ty (w .fst))) ↓ ∧ᵖ λ q↓
      → ty₁ a* ! ty↓ ≡ ty₁ (return (ty (w .fst))) ! q↓
    q = transp↓! (cong ty₁ (w .snd)) ty↓
    val≡ : [ ty₁ a* ] ! [ty₁a]↓ ≡ cʰ ! tt*
    val≡ = trans (cong [_]₀ (q .∧e₂)) refl

  kty₁-a : ∀ a* → [ ty₁ a* ] ≡ cʰ → [ a* ] ≡ tʰ
  kty₁-a a* kty = mk≡↓ (∧i tt* , a↓) tt* kind
    where
    [ty₁a]↓ : [ ty₁ a* ] ↓
    [ty₁a]↓ = transp↓⁻ kty tt*
    ty₁a↓ : ty₁ a* ↓
    ty₁a↓ = []⁻ (ty₁ a*) [ty₁a]↓
    a↓ : a* ↓
    a↓ = ty₁⁻ a* ty₁a↓
    kind : [ a* ! a↓ ]₀ ≡ t̂
    kind = ty₁a↓ .∧e₂ .∧e₁

  Con₀ : (γ : Atom) → [ γ ]₀ ≡ ĉ → MA.Con
  Con₀ γ kγ = ConΣ₀→Con (γ , kγ)

  con-Con₀ : (γ : Atom) → (kγ : [ γ ]₀ ≡ ĉ) → con (Con₀ γ kγ) ≡ γ
  con-Con₀ (con γ) refl = refl

  Ty₀ : (a : Atom) → [ a ]₀ ≡ t̂ → MA.Ty
  Ty₀ a ka = TyΣ₀→Ty (a , ka)

  ty₁₀-Ty₀ : (a : Atom) → (ka : [ a ]₀ ≡ t̂)
    → con (MA.ty₁ (Ty₀ a ka)) ≡ ty₁₀ a ka
  ty₁₀-Ty₀ (ty a) refl = refl

  Ty₀₁ : (γ a : Atom)
    → (kγ : [ γ ]₀ ≡ ĉ)
    → (ka : [ a ]₀ ≡ t̂)
    → ty₁₀ a ka ≡ γ
    → MA.ty₁ (Ty₀ a ka) ≡ Con₀ γ kγ
  Ty₀₁ γ a kγ ka a₁ =
    con-inj (trans (ty₁₀-Ty₀ a ka) (trans a₁ (sym (con-Con₀ γ kγ))))

  con↓ : (γʰ : CT) → [ γʰ ] ≡ cʰ → γʰ ↓
  con↓ γʰ kγ = transp↓⁻ kγ tt* .∧e₂

  getConAtom : (γʰ : CT) → (kγ : [ γʰ ] ≡ cʰ) → Atom
  getConAtom γʰ kγ = γʰ ! (con↓ γʰ kγ)

  conKind : (γʰ : CT) → (kγ : [ γʰ ] ≡ cʰ) → [ getConAtom γʰ kγ ]₀ ≡ ĉ
  conKind γʰ kγ = transp!⁻ kγ tt*

  getConΣ₀ : (γʰ : CT) → (kγ : [ γʰ ] ≡ cʰ) → ConΣ₀
  getConΣ₀ γʰ kγ = getConAtom γʰ kγ , conKind γʰ kγ

  getCon : (γʰ : CT) → (kγ : [ γʰ ] ≡ cʰ) → MA.Con
  getCon γʰ kγ = ConΣ₀→Con (getConΣ₀ γʰ kγ)

  ty↓ : (aʰ : CT) → (ka : [ aʰ ] ≡ tʰ) → aʰ ↓
  ty↓ aʰ ka = transp↓⁻ ka tt* .∧e₂

  []↓ : ∀ x → x ↓ → [ x ] ↓
  []↓ x x↓ = ∧i tt* , x↓

  getTyAtom : (aʰ : CT) → (ka : [ aʰ ] ≡ tʰ) → Atom
  getTyAtom aʰ ka = aʰ ! (ty↓ aʰ ka)

  tyKind : (aʰ : CT) → (ka : [ aʰ ] ≡ tʰ) → [ getTyAtom aʰ ka ]₀ ≡ t̂
  tyKind aʰ ka = transp!⁻ ka tt*

  ty₁↓ : (aʰ : CT) → (ka : [ aʰ ] ≡ tʰ) → ty₁ aʰ ↓
  ty₁↓ aʰ ka = ∧i ty↓ aʰ ka , ∧i tyKind aʰ ka , tt*

  getTy₁-kind : (γʰ aʰ : CT)
    → (kγ : [ γʰ ] ≡ cʰ)
    → (ka : [ aʰ ] ≡ tʰ)
    → (ka₁ : ty₁ aʰ ≡ γʰ)
    → ty₁₀ (getTyAtom aʰ ka) (tyKind aʰ ka) ≡ getConAtom γʰ kγ
  getTy₁-kind γʰ aʰ kγ ka ka₁ = transp!⁻ ka₁ (con↓ γʰ kγ)

  getTyΣ₀ : (aʰ : CT) → (ka : [ aʰ ] ≡ tʰ) → TyΣ₀
  getTyΣ₀ aʰ ka = getTyAtom aʰ ka , tyKind aʰ ka

  getTy : (aʰ : CT) → (ka : [ aʰ ] ≡ tʰ) → MA.Ty
  getTy aʰ ka = TyΣ₀→Ty (getTyΣ₀ aʰ ka)

  ConΣ : Set _
  ConΣ = ΣP CT λ γ → [ γ ] ≡ cʰ
  ConΣ→Con : ConΣ → MA.Con
  ConΣ→Con (γ , kγ) = []≡cʰ→Con γ kγ
  Con→ConΣ : MA.Con → ConΣ
  Con→ConΣ γ = (return (con γ) , mk≡↓ (∧i tt* , tt*) tt* refl)
  TyΣ : Set _
  TyΣ = ΣP CT λ a → [ a ] ≡ tʰ
  TyΣ→Ty : TyΣ → MA.Ty
  TyΣ→Ty (a , ka) = []≡tʰ→Ty a ka
  Ty→TyΣ : MA.Ty → TyΣ
  Ty→TyΣ a = (return (ty a) , mk≡↓ (∧i tt* , tt*) tt* refl)

  ConΣ₀→ConΣ : ConΣ₀ → ConΣ
  ConΣ₀→ConΣ (γ , kγ) = return γ , mk≡↓ (∧i tt* , tt*) tt* kγ
  TyΣ₀→TyΣ : TyΣ₀ → TyΣ
  TyΣ₀→TyΣ (a , ka) = return a , mk≡↓ (∧i tt* , tt*) tt* ka
  ConΣ→ConΣ₀ : ConΣ → ConΣ₀
  ConΣ→ConΣ₀ (γ , kγ) =
      γ ! con↓ γ kγ
    , cong [_]₀ (transp! ([]≡cʰ-beta γ kγ) (con↓ γ kγ))
  TyΣ→TyΣ₀ : TyΣ → TyΣ₀
  TyΣ→TyΣ₀ (a , ka) =
      a ! ty↓ a ka
    , cong [_]₀ (transp! ([]≡tʰ-beta a ka) (ty↓ a ka))

  kk̂ : [ kʰ ] ≡ kʰ
  kk̂ = mk≡↓ (∧i tt* , tt*) tt* refl

  kĉ : [ cʰ ] ≡ kʰ
  kĉ = mk≡↓ (∧i tt* , tt*) tt* refl

  kt̂ : [ tʰ ] ≡ kʰ
  kt̂ = mk≡↓ (∧i tt* , tt*) tt* refl

  module _ where
    ∙₀ : Atom
    ∙₀ = con MA.∙

    ∙ : CT
    ∙ = return ∙₀

    k∙₀ : [ ∙₀ ]₀ ≡ ĉ
    k∙₀ = refl

    ∙≡return : ∙ ≡ return ∙₀
    ∙≡return = refl

    record ∙-Data : Prop (lsuc ℓA) where
      ∙↓ : ∙ ↓
      ∙↓ = tt*
      k∙! : [ ∙ ] ! ([]↓ ∙ ∙↓) ≡ ĉ
      k∙! = k∙₀
      k∙ : [ ∙ ] ≡ cʰ
      k∙ = mk≡↓ ([]↓ ∙ ∙↓) tt* k∙!

    ∙↓view : (∙↓ : ∙ ↓) → ∙-Data
    ∙↓view ∙↓ = record {}

    ∙-view : (k∙ : [ ∙ ] ≡ cʰ) → ∙-Data
    ∙-view k∙ = ∙↓view (con↓ _ k∙)

    ∙-data : ∙-Data
    ∙-data = record {}

  module _ where
    ▷₀ : (γ a : Atom) → (kγ : [ γ ]₀ ≡ ĉ) → (ka : [ a ]₀ ≡ t̂) → ty₁₀ a ka ≡ γ → Atom
    ▷₀ (con γ) (ty a) kγ ka a₁ = con (MA.▷ γ a (con-inj a₁))

    k▷₀ : (γ a : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → [ ▷₀ γ a kγ ka a₁ ]₀ ≡ ĉ
    k▷₀ (con γ) (ty a) kγ ka a₁ = refl

    Con₀-▷₀ : (γ a : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → Con₀ (▷₀ γ a kγ ka a₁) (k▷₀ γ a kγ ka a₁)
        ≡ MA.▷ (Con₀ γ kγ) (Ty₀ a ka) (Ty₀₁ γ a kγ ka a₁)
    Con₀-▷₀ (con γ) (ty a) kγ ka a₁ = refl

    ▷Σ₀ : (γ : ConΣ₀) → (a : TyΣ₀) → ty₁₀ (a .fst) (a .snd) ≡ γ .fst → ConΣ₀
    ▷Σ₀ (γ , kγ) (a , ka) a₁ = ▷₀ γ a kγ ka a₁ , k▷₀ γ a kγ ka a₁

    ▷ : CT → CT → CT
    ▷ γʰ aʰ =
      γʰ >>= λ γ →
      aʰ >>= λ a →
      assume ([ γ ]₀ ≡ ĉ) λ kγ →
      assume ([ a ]₀ ≡ t̂) λ ka →
      assume (ty₁₀ a ka ≡ γ) λ ka₁ →
      return (▷₀ γ a kγ ka ka₁)

    ▷≡return : ∀ γ̂ â
      → (kγ : [ γ̂ ]₀ ≡ ĉ)
      → (ka : [ â ]₀ ≡ t̂)
      → (ka₁ : ty₁₀ â ka ≡ γ̂)
      → ▷ (return γ̂) (return â) ≡ return (▷₀ γ̂ â kγ ka ka₁)
    ▷≡return γ̂ â kγ ka ka₁ =
      mk≡↓ (∧i tt* , ∧i tt* , ∧i kγ , ∧i ka , ∧i ka₁ , tt*) tt* refl

    record ▷-Data (γ a : CT) : Prop (lsuc ℓA) where
      field
        γ↓ : γ ↓
        a↓ : a ↓

      γ! : Atom
      γ! = γ ! γ↓
      a! : Atom
      a! = a ! a↓

      field
        kγ! : [ γ! ]₀ ≡ ĉ
        ka! : [ a! ]₀ ≡ t̂
        ka₁! : ty₁₀ a! ka! ≡ γ!

      kγ : [ γ ] ≡ cʰ
      kγ = mk≡↓ (∧i tt* , γ↓) tt* kγ!
      ka : [ a ] ≡ tʰ
      ka = mk≡↓ (∧i tt* , a↓) tt* ka!
      ka₁ : ty₁ a ≡ γ
      ka₁ = mk≡↓ (∧i a↓ , (∧i ka! , tt*)) γ↓ ka₁!

      ▷↓ : ▷ γ a ↓
      ▷↓ = ∧i γ↓ ,
          ∧i a↓ ,
          ∧i kγ! ,
          ∧i ka! ,
          ∧i ka₁! ,
          tt*
      k▷! : [ ▷ γ a ] ! (∧i tt* , ▷↓) ≡ ĉ
      k▷! = k▷₀ γ! a! kγ! ka! ka₁!

      k▷ : [ ▷ γ a ] ≡ cʰ
      k▷ = mk≡↓ (∧i tt* , ▷↓) tt* k▷!

    ▷↓view : (γ : CT) (a : CT) (▷↓ : ▷ γ a ↓) → ▷-Data γ a
    ▷↓view γ a ▷↓ = record
      { γ↓ = ▷↓ .∧e₁
      ; a↓ = ▷↓ .∧e₂ .∧e₁
      ; kγ! = ▷↓ .∧e₂ .∧e₂ .∧e₁
      ; ka! = ▷↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; ka₁! = ▷↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁ }

    ▷-view : (γ : CT) (a : CT) (k▷ : [ ▷ γ a ] ≡ cʰ) → ▷-Data γ a
    ▷-view γ a k▷ = ▷↓view γ a (con↓ _ k▷)

    ▷-data : (γ a : CT)
      → (kγ : [ γ ] ≡ cʰ)
      → (ka : [ a ] ≡ tʰ)
      → (ka₁ : ty₁ a ≡ γ)
      → ▷-Data γ a
    ▷-data γ a kγ ka ka₁ = record
      { γ↓ = con↓ γ kγ
      ; a↓ = ty↓ a ka
      ; kγ! = conKind γ kγ
      ; ka! = tyKind a ka
      ; ka₁! = getTy₁-kind γ a kγ ka ka₁
      }

    ▷-observable : ∀ γ a
      → W.Observable obsStr (▷ γ a)
      → [ ▷ γ a ] ≡ cʰ
    ▷-observable γ a (W.conᵒ k▷) = k▷
    ▷-observable γ a (W.tyᵒ k▷) = ⊥e (cʰ≢tʰ (trans (sym k▷') k▷))
      where
      ▷↓ : ▷ γ a ↓
      ▷↓ = []⁻ (▷ γ a) (transp↓⁻ k▷ tt*)
      k▷' : [ ▷ γ a ] ≡ cʰ
      k▷' = ▷-Data.k▷ (▷↓view γ a ▷↓)


  module _ where
    u₀ : (γ : Atom) → (kγ : [ γ ]₀ ≡ ĉ) → Atom
    u₀ γ kγ = ty (MA.u (Con₀ γ kγ))

    ku₀ : (γ : Atom) → (kγ : [ γ ]₀ ≡ ĉ) → [ u₀ γ kγ ]₀ ≡ t̂
    ku₀ γ kγ = refl

    u₁₀ : (γ : Atom) → (kγ : [ γ ]₀ ≡ ĉ)
      → ty₁₀ (u₀ γ kγ) (ku₀ γ kγ) ≡ γ
    u₁₀ γ kγ =
      trans
        (sym (ty₁₀-Ty₀ (u₀ γ kγ) (ku₀ γ kγ)))
        (trans (cong con (MA.u₁ (Con₀ γ kγ))) (con-Con₀ γ kγ))

    u : CT → CT
    u γʰ =
      γʰ >>= λ γ →
      assume ([ γ ]₀ ≡ ĉ) λ kγ →
      return (u₀ γ kγ)

    u≡return : ∀ γ̂
      → (kγ : [ γ̂ ]₀ ≡ ĉ)
      → u (return γ̂) ≡ return (u₀ γ̂ kγ)
    u≡return γ̂ kγ = mk≡↓ (∧i tt* , ∧i kγ , tt*) tt* refl

    record u-Data (γ : CT) : Prop (lsuc ℓA) where
      field
        u↓ : u γ ↓
        γ↓ : γ ↓
      γ! : Atom
      γ! = γ ! γ↓
      field
        kγ! : [ γ! ]₀ ≡ ĉ
        ku₁! : ty₁₀ (u₀ γ! kγ!) refl ≡ γ!
      kγ : [ γ ] ≡ cʰ
      kγ = mk≡↓ (∧i tt* , γ↓) tt* kγ!
      ku : [ u γ ] ≡ tʰ
      ku = mk≡↓ (∧i tt* , ∧i γ↓ , ∧i kγ! , tt*) tt* refl
      ku₁ : ty₁ (u γ) ≡ γ
      ku₁ = mk≡↓ (∧i ∧i γ↓ , (∧i kγ! , tt*) , ∧i refl , tt*) γ↓ ku₁!

    u-view : (γ : CT) (ku : [ u γ ] ≡ tʰ) → u-Data γ
    u-view γ ku = record
      { u↓ = u↓
      ; γ↓ = u↓ .∧e₁
      ; kγ! = u↓ .∧e₂ .∧e₁
      ; ku₁! = u₁₀ (γ ! (u↓ .∧e₁)) (u↓ .∧e₂ .∧e₁)
      }
      where
      u↓ : u γ ↓
      u↓ = ty↓ _ ku

    u-data : (γ : CT) → (kγ : [ γ ] ≡ cʰ) → u-Data γ
    u-data γ kγ = record
      { u↓ = ∧i con↓ γ kγ , ∧i conKind γ kγ , tt*
      ; γ↓ = con↓ γ kγ
      ; kγ! = conKind γ kγ
      ; ku₁! = u₁₀ (γ ! con↓ γ kγ) (conKind γ kγ) }

    u-observable : ∀ γ
      → W.Observable obsStr (u γ)
      → [ u γ ] ≡ tʰ
    u-observable γ (W.tyᵒ ku) = ku
    u-observable γ (W.conᵒ ku) = ⊥e (cʰ≢tʰ (trans (sym ku) kt))
      where
      d : u γ ↓
      d = []⁻ (u γ) (transp↓⁻ ku tt*)
      kt : [ u γ ] ≡ tʰ
      kt = mk≡↓ (∧i tt* , d) tt* (ku₀ (γ ! d .∧e₁) (d .∧e₂ .∧e₁))

  module _ where
    π₀ : (γ a b : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → (kb : [ b ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b kb ≡ ▷₀ γ a kγ ka a₁)
      → Atom
    π₀ γ a b kγ ka a₁ kb b₁ =
      ty (MA.π (Con₀ γ kγ)
              (Ty₀ a ka)
              (Ty₀ b kb)
              (Ty₀₁ γ a kγ ka a₁)
              (trans (Ty₀₁ (▷₀ γ a kγ ka a₁) b (k▷₀ γ a kγ ka a₁) kb b₁)
                      (Con₀-▷₀ γ a kγ ka a₁)))

    kπ₀ : (γ a b : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → (kb : [ b ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b kb ≡ ▷₀ γ a kγ ka a₁)
      → [ π₀ γ a b kγ ka a₁ kb b₁ ]₀ ≡ t̂
    kπ₀ γ a b kγ ka a₁ kb b₁ = refl

    π₁₀ : (γ a b : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → (kb : [ b ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b kb ≡ ▷₀ γ a kγ ka a₁)
      → ty₁₀ (π₀ γ a b kγ ka a₁ kb b₁) (kπ₀ γ a b kγ ka a₁ kb b₁) ≡ γ
    π₁₀ γ a b kγ ka a₁ kb b₁ =
      trans
        (sym (ty₁₀-Ty₀ (π₀ γ a b kγ ka a₁ kb b₁) (kπ₀ γ a b kγ ka a₁ kb b₁)))
        (trans
          (cong con
            (MA.π₁ (Con₀ γ kγ)
                  (Ty₀ a ka)
                  (Ty₀ b kb)
                  (Ty₀₁ γ a kγ ka a₁)
                  (trans (Ty₀₁ (▷₀ γ a kγ ka a₁) b (k▷₀ γ a kγ ka a₁) kb b₁)
                        (Con₀-▷₀ γ a kγ ka a₁))))
          (con-Con₀ γ kγ))

    π : CT → CT → CT → CT
    π γʰ aʰ bʰ =
      γʰ >>= λ γ →
      aʰ >>= λ a →
      bʰ >>= λ b →
      assume ([ γ ]₀ ≡ ĉ) λ kγ →
      assume ([ a ]₀ ≡ t̂) λ ka →
      assume (ty₁₀ a ka ≡ γ) λ ka₁ →
      assume ([ b ]₀ ≡ t̂) λ kb →
      assume (ty₁₀ b kb ≡ ▷₀ γ a kγ ka ka₁) λ kb₁ →
      return (π₀ γ a b kγ ka ka₁ kb kb₁)

    π≡return : ∀ γ̂ â b̂
      → (kγ : [ γ̂ ]₀ ≡ ĉ)
      → (ka : [ â ]₀ ≡ t̂)
      → (a₁ : ty₁₀ â ka ≡ γ̂)
      → (kb : [ b̂ ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b̂ kb ≡ ▷₀ γ̂ â kγ ka a₁)
      → π (return γ̂) (return â) (return b̂)
        ≡ return (π₀ γ̂ â b̂ kγ ka a₁ kb b₁)
    π≡return γ̂ â b̂ kγ ka a₁ kb b₁ =
      mk≡↓
        (∧i tt* , ∧i tt* , ∧i tt* ,
        ∧i kγ , ∧i ka , ∧i a₁ , ∧i kb , ∧i b₁ , tt*)
        tt* refl

    record π-Data (γ a b : CT) : Prop (lsuc ℓA) where
      field
        γ↓ : γ ↓
        a↓ : a ↓
        b↓ : b ↓
      γ! : Atom
      γ! = γ ! γ↓
      a! : Atom
      a! = a ! a↓
      b! : Atom
      b! = b ! b↓
      field
        kγ! : [ γ! ]₀ ≡ ĉ
        ka! : [ a! ]₀ ≡ t̂
        ka₁! : ty₁₀ a! ka! ≡ γ!
        kb! : [ b! ]₀ ≡ t̂
        kb₁! : ty₁₀ b! kb! ≡ ▷₀ γ! a! kγ! ka! ka₁!
      kπ! : [ π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁! ]₀ ≡ t̂
      kπ! = refl
      π↓ : π γ a b ↓
      π↓ = ∧i γ↓ , ∧i a↓ , ∧i b↓ , ∧i kγ! , ∧i ka! , ∧i ka₁! , ∧i kb! , ∧i kb₁! , tt*
      kπ : [ π γ a b ] ≡ tʰ
      kπ = mk≡↓ ([]↓ (π γ a b) π↓) tt* kπ!
      π-ty₁ : ty₁ (π γ a b) ≡ γ
      kγ : [ γ ] ≡ cʰ
      kγ = mk≡↓ (∧i tt* , γ↓) tt* kγ!
      ka : [ a ] ≡ tʰ
      ka = mk≡↓ (∧i tt* , a↓) tt* ka!
      ka₁ : ty₁ a ≡ γ
      ka₁ = mk≡↓ (∧i a↓ , (∧i ka! , tt*)) γ↓ ka₁!
      kb : [ b ] ≡ tʰ
      kb = mk≡↓ (∧i tt* , b↓) tt* kb!
      kb₁ : ty₁ b ≡ ▷ γ a
      kb₁ = mk≡↓ (∧i b↓ , (∧i kb! , tt*))
        (con↓ (▷ γ a) (▷-Data.k▷ (▷-data γ a kγ ka ka₁))) kb₁!
      π-ty₁ = mk≡↓ l↓ r↓ val≡
        where
        l↓ : ty₁ (π γ a b) ↓
        l↓ = ∧i π↓ , ∧i transp!⁻ kπ tt* , tt*
        r↓ : γ ↓
        r↓ = γ↓
        val≡ : ty₁ (π γ a b) ! l↓ ≡ γ ! r↓
        val≡ = π₁₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!

    π-view : (γ a b : CT) (kπ : [ π γ a b ] ≡ tʰ) → π-Data γ a b
    π-view γ a b kπ = record
      { γ↓ = π↓ .∧e₁
      ; a↓ = π↓ .∧e₂ .∧e₁
      ; b↓ = π↓ .∧e₂ .∧e₂ .∧e₁
      ; kγ! = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; ka! = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; ka₁! = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kb! = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kb₁! = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      }
      where
      π↓ : π γ a b ↓
      π↓ = ty↓ _ kπ

    π-data : (γ a b : CT)
      → (kγ : [ γ ] ≡ cʰ)
      → (ka : [ a ] ≡ tʰ)
      → (ka₁ : ty₁ a ≡ γ)
      → (kb : [ b ] ≡ tʰ)
      → (kb₁ : ty₁ b ≡ ▷ γ a)
      → π-Data γ a b
    π-data γ a b kγ ka ka₁ kb kb₁ = record
      { γ↓ = con↓ γ kγ
      ; a↓ = ty↓ a ka
      ; b↓ = ty↓ b kb
      ; kγ! = conKind γ kγ
      ; ka! = tyKind a ka
       ; ka₁! = getTy₁-kind γ a kγ ka ka₁
      ; kb! = tyKind b kb
       ; kb₁! = getTy₁-kind (▷ γ a) b
           (▷-Data.k▷ (▷-data γ a kγ ka ka₁)) kb kb₁
      }

    π-observable : ∀ γ a b
      → W.Observable obsStr (π γ a b)
      → [ π γ a b ] ≡ tʰ
    π-observable γ a b (W.tyᵒ kπ) = kπ
    π-observable γ a b (W.conᵒ kπ) = ⊥e (cʰ≢tʰ (trans (sym kπ) kt))
      where
      d : π γ a b ↓
      d = []⁻ (π γ a b) (transp↓⁻ kπ tt*)
      γ! = γ ! d .∧e₁
      a! = a ! d .∧e₂ .∧e₁
      b! = b ! d .∧e₂ .∧e₂ .∧e₁
      kγ! = d .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ka! = d .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ka₁! = d .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      kb! = d .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      kb₁! = d .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      kt : [ π γ a b ] ≡ tʰ
      kt = mk≡↓ (∧i tt* , d) tt* (kπ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!)



  module _ where
    π∞₀ : (γ : Atom)
      → (X : Set)
      → (b : X → Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (kb : ∀ x → [ b x ]₀ ≡ t̂)
      → (b₁ : ∀ x → ty₁₀ (b x) (kb x) ≡ γ)
      → Atom
    π∞₀ γ X b kγ kb b₁ =
      ty (MA.π∞ (Con₀ γ kγ) X
                (λ x → Ty₀ (b x) (kb x))
                (λ x → Ty₀₁ γ (b x) kγ (kb x) (b₁ x)))

    kπ∞₀ : (γ : Atom)
      → (X : Set)
      → (b : X → Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (kb : ∀ x → [ b x ]₀ ≡ t̂)
      → (b₁ : ∀ x → ty₁₀ (b x) (kb x) ≡ γ)
      → [ π∞₀ γ X b kγ kb b₁ ]₀ ≡ t̂
    kπ∞₀ γ X b kγ kb b₁ = refl

    π∞₁₀ : (γ : Atom)
      → (X : Set)
      → (b : X → Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (kb : ∀ x → [ b x ]₀ ≡ t̂)
      → (b₁ : ∀ x → ty₁₀ (b x) (kb x) ≡ γ)
      → ty₁₀ (π∞₀ γ X b kγ kb b₁) (kπ∞₀ γ X b kγ kb b₁) ≡ γ
    π∞₁₀ (con γ) X b kγ kb b₁ =
      ty₁₀ (π∞₀ (con γ) X b kγ kb b₁) (kπ∞₀ (con γ) X b kγ kb b₁)
        ≡⟨ refl ⟩
        con (MA.ty₁
            (MA.π∞ γ X (λ x → Ty₀ (b x) (kb x))
              (λ x → Ty₀₁ (con γ) (b x) kγ (kb x) (b₁ x))))
        ≡⟨ cong con
            (MA.π∞₁ γ X (λ x → Ty₀ (b x) (kb x))
              (λ x → Ty₀₁ (con γ) (b x) kγ (kb x) (b₁ x))) ⟩
      con γ ∎

    π∞ : (γʰ : CT) (X : Set) (b : X → CT) → CT
    π∞ γʰ X bʰ =
      γʰ >>= λ γ →
      merge bʰ >>= λ b →
      assume ([ γ ]₀ ≡ ĉ) λ kγ →
      assume (∀ x → [ b x ]₀ ≡ t̂) λ kb →
      assume (∀ x → ty₁₀ (b x) (kb x) ≡ γ) λ kb₁ →
      return (π∞₀ γ X b kγ kb kb₁)

    π∞≡return : ∀ γ̂ X b̂
      → (kγ : [ γ̂ ]₀ ≡ ĉ)
      → (kb : ∀ x → [ b̂ x ]₀ ≡ t̂)
      → (b₁ : ∀ x → ty₁₀ (b̂ x) (kb x) ≡ γ̂)
      → π∞ (return γ̂) X (λ x → return (b̂ x))
        ≡ return (π∞₀ γ̂ X b̂ kγ kb b₁)
    π∞≡return γ̂ X b̂ kγ kb b₁ =
      mk≡↓ (∧i tt* , (∧i (λ _ → tt*) , ∧i kγ , ∧i kb , ∧i b₁ , tt*))
          tt*
          refl

    record π∞-Data (γ : CT) (X : Set) (b : X → CT) : Prop (lsuc ℓA) where
      field
        π∞↓ : π∞ γ X b ↓
        γ↓ : γ ↓
        b↓ : ∀ x → b x ↓
      γ! : Atom
      γ! = γ ! γ↓
      b! : X → Atom
      b! x = b x ! b↓ x
      field
        kγ! : [ γ! ]₀ ≡ ĉ
        kb! : ∀ x → [ b! x ]₀ ≡ t̂
        kb₁! : ∀ x → ty₁₀ (b! x) (kb! x) ≡ γ!
        kπ∞ : [ π∞ γ X b ] ≡ tʰ
      kγ : [ γ ] ≡ cʰ
      kγ = mk≡↓ (∧i tt* , γ↓) tt* kγ!
      kb : ∀ x → [ b x ] ≡ tʰ
      kb x = mk≡↓ (∧i tt* , b↓ x) tt* (kb! x)
      kb₁ : ∀ x → ty₁ (b x) ≡ γ
      kb₁ x = mk≡↓ (∧i b↓ x , (∧i kb! x , tt*)) γ↓ (kb₁! x)
      π∞-ty₁ : ty₁ (π∞ γ X b) ≡ γ
      π∞-ty₁ = mk≡↓ l↓ r↓ val≡
        where
        l↓ : ty₁ (π∞ γ X b) ↓
        l↓ = ∧i ty↓ (π∞ γ X b) kπ∞ , ∧i refl , tt*
        r↓ : γ ↓
        r↓ = γ↓
        val≡ : ty₁ (π∞ γ X b) ! l↓ ≡ γ ! r↓
        val≡ = π∞₁₀ γ! X b! kγ! kb! kb₁!

    π∞-view : (γ : CT) (X : Set) (b : X → CT)
      → [ π∞ γ X b ] ≡ tʰ → π∞-Data γ X b
    π∞-view γ X b kπ∞ = record
      { π∞↓ = π∞↓
      ; γ↓ = π∞↓ .∧e₁
      ; b↓ = π∞↓ .∧e₂ .∧e₁
      ; kγ! = π∞↓ .∧e₂ .∧e₂ .∧e₁
      ; kb! = π∞↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kb₁! = π∞↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kπ∞ = kπ∞
      }
      where
      π∞↓ : π∞ γ X b ↓
      π∞↓ = ty↓ _ kπ∞

    kπ∞ : (γʰ : CT) (X : Set) (bʰ : X → CT)
      → [ γʰ ] ≡ cʰ
      → (∀ x → [ bʰ x ] ≡ tʰ)
      → (∀ x → ty₁ (bʰ x) ≡ γʰ)
      → [ π∞ γʰ X bʰ ] ≡ tʰ
    kπ∞ γʰ X bʰ kγ kb kb₁ = mk≡↓ l↓ tt* refl
      where
      π∞↓ : π∞ γʰ X bʰ ↓
      π∞↓ =
        ∧i con↓ γʰ kγ ,
        ∧i (λ x → ty↓ (bʰ x) (kb x)) ,
        ∧i (conKind γʰ kγ) ,
        ∧i (λ x → tyKind (bʰ x) (kb x)) ,
        ∧i (λ x → getTy₁-kind γʰ (bʰ x) kγ (kb x) (kb₁ x)) ,
        tt*
      l↓ : [ π∞ γʰ X bʰ ] ↓
      l↓ = ∧i tt* , π∞↓

    π∞-observable : ∀ γ X (b : X → CT)
      → W.Observable obsStr (π∞ γ X b)
      → [ π∞ γ X b ] ≡ tʰ
    π∞-observable γ X b (W.tyᵒ kπ∞) = kπ∞
    π∞-observable γ X b (W.conᵒ kπ∞) = ⊥e (cʰ≢tʰ (trans (sym kπ∞) kt))
      where
      d : π∞ γ X b ↓
      d = []⁻ (π∞ γ X b) (transp↓⁻ kπ∞ tt*)
      γ! = γ ! d .∧e₁
      b! : X → Atom
      b! x = b x ! (d .∧e₂ .∧e₁) x
      kγ! = d .∧e₂ .∧e₂ .∧e₁
      kb! : ∀ x → [ b! x ]₀ ≡ t̂
      kb! x = (d .∧e₂ .∧e₂ .∧e₂ .∧e₁) x
      kb₁! : ∀ x → ty₁₀ (b! x) (kb! x) ≡ γ!
      kb₁! x = (d .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁) x
      kt : [ π∞ γ X b ] ≡ tʰ
      kt = mk≡↓ (∧i tt* , d) tt* (kπ∞₀ γ! X b! kγ! kb! kb₁!)


  -- σ
  module _ where
    σ₀ : (γ a b : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → (kb : [ b ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b kb ≡ ▷₀ γ a kγ ka a₁)
      → Atom
    σ₀ γ a b kγ ka a₁ kb b₁ =
      ty (MA.σ (Con₀ γ kγ)
              (Ty₀ a ka)
              (Ty₀ b kb)
              (Ty₀₁ γ a kγ ka a₁)
              (trans (Ty₀₁ (▷₀ γ a kγ ka a₁) b (k▷₀ γ a kγ ka a₁) kb b₁)
                      (Con₀-▷₀ γ a kγ ka a₁)))

    kσ₀ : (γ a b : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → (kb : [ b ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b kb ≡ ▷₀ γ a kγ ka a₁)
      → [ σ₀ γ a b kγ ka a₁ kb b₁ ]₀ ≡ t̂
    kσ₀ γ a b kγ ka a₁ kb b₁ = refl

    σ₁₀ : (γ a b : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → (kb : [ b ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b kb ≡ ▷₀ γ a kγ ka a₁)
      → ty₁₀ (σ₀ γ a b kγ ka a₁ kb b₁) (kσ₀ γ a b kγ ka a₁ kb b₁) ≡ γ
    σ₁₀ γ a b kγ ka a₁ kb b₁ =
      trans
        (sym (ty₁₀-Ty₀ (σ₀ γ a b kγ ka a₁ kb b₁) (kσ₀ γ a b kγ ka a₁ kb b₁)))
        (trans
          (cong con
            (MA.σ₁ (Con₀ γ kγ)
                  (Ty₀ a ka)
                  (Ty₀ b kb)
                  (Ty₀₁ γ a kγ ka a₁)
                  (trans (Ty₀₁ (▷₀ γ a kγ ka a₁) b (k▷₀ γ a kγ ka a₁) kb b₁)
                        (Con₀-▷₀ γ a kγ ka a₁))))
          (con-Con₀ γ kγ))


    σ : CT → CT → CT → CT
    σ γʰ aʰ bʰ =
      γʰ >>= λ γ →
      aʰ >>= λ a →
      bʰ >>= λ b →
      assume ([ γ ]₀ ≡ ĉ) λ kγ →
      assume ([ a ]₀ ≡ t̂) λ ka →
      assume (ty₁₀ a ka ≡ γ) λ ka₁ →
      assume ([ b ]₀ ≡ t̂) λ kb →
      assume (ty₁₀ b kb ≡ ▷₀ γ a kγ ka ka₁) λ kb₁ →
      return (σ₀ γ a b kγ ka ka₁ kb kb₁)

    σ≡return : ∀ γ̂ â b̂
      → (kγ : [ γ̂ ]₀ ≡ ĉ)
      → (ka : [ â ]₀ ≡ t̂)
      → (a₁ : ty₁₀ â ka ≡ γ̂)
      → (kb : [ b̂ ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b̂ kb ≡ ▷₀ γ̂ â kγ ka a₁)
      → σ (return γ̂) (return â) (return b̂)
        ≡ return (σ₀ γ̂ â b̂ kγ ka a₁ kb b₁)
    σ≡return γ̂ â b̂ kγ ka a₁ kb b₁ =
      mk≡↓
        (∧i tt* , ∧i tt* , ∧i tt* ,
        ∧i kγ , ∧i ka , ∧i a₁ , ∧i kb , ∧i b₁ , tt*)
        tt* refl

    record σ-Data (γ a b : CT) : Prop (lsuc ℓA) where
      field
        σ↓ : σ γ a b ↓
        γ↓ : γ ↓
        a↓ : a ↓
        b↓ : b ↓
      γ! : Atom
      γ! = γ ! γ↓
      a! : Atom
      a! = a ! a↓
      b! : Atom
      b! = b ! b↓
      field
        kγ! : [ γ! ]₀ ≡ ĉ
        ka! : [ a! ]₀ ≡ t̂
        ka₁! : ty₁₀ a! ka! ≡ γ!
        kb! : [ b! ]₀ ≡ t̂
        kb₁! : ty₁₀ b! kb! ≡ ▷₀ γ! a! kγ! ka! ka₁!
        κσ : [ σ γ a b ] ≡ tʰ
      kγ : [ γ ] ≡ cʰ
      kγ = mk≡↓ (∧i tt* , γ↓) tt* kγ!
      ka : [ a ] ≡ tʰ
      ka = mk≡↓ (∧i tt* , a↓) tt* ka!
      ka₁ : ty₁ a ≡ γ
      ka₁ = mk≡↓ (∧i a↓ , (∧i ka! , tt*)) γ↓ ka₁!
      kb : [ b ] ≡ tʰ
      kb = mk≡↓ (∧i tt* , b↓) tt* kb!
      k▷ : [ ▷ γ a ] ≡ cʰ
      k▷ = ▷-Data.k▷ (▷-data γ a kγ ka ka₁)
      kb₁ : ty₁ b ≡ ▷ γ a
      kb₁ = mk≡↓ (∧i b↓ , (∧i kb! , tt*))
        (con↓ (▷ γ a) k▷) kb₁!
      σ-ty₁ : ty₁ (σ γ a b) ≡ γ
      σ-ty₁ = mk≡↓ l↓ r↓ val≡
        where
        l↓ : ty₁ (σ γ a b) ↓
        l↓ = ∧i σ↓ , ∧i transp!⁻ κσ tt* , tt*
        r↓ : γ ↓
        r↓ = γ↓
        val≡ : ty₁ (σ γ a b) ! l↓ ≡ γ ! r↓
        val≡ = σ₁₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!

    σ-view : (γ a b : CT) (kσ : [ σ γ a b ] ≡ tʰ) → σ-Data γ a b
    σ-view γ a b kσ = record
      { σ↓ = σ↓
      ; γ↓ = σ↓ .∧e₁
      ; a↓ = σ↓ .∧e₂ .∧e₁
      ; b↓ = σ↓ .∧e₂ .∧e₂ .∧e₁
      ; kγ! = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; ka! = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; ka₁! = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kb! = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kb₁! = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; κσ = kσ
      }
      where
      σ↓ : σ γ a b ↓
      σ↓ = ty↓ _ kσ

    σ-data : (γ a b : CT)
      → (kγ : [ γ ] ≡ cʰ)
      → (ka : [ a ] ≡ tʰ)
      → (ka₁ : ty₁ a ≡ γ)
      → (kb : [ b ] ≡ tʰ)
      → (kb₁ : ty₁ b ≡ ▷ γ a)
      → σ-Data γ a b
    σ-data γ a b kγ ka ka₁ kb kb₁ = record
      { σ↓ = σ↓
      ; γ↓ = con↓ γ kγ
      ; a↓ = ty↓ a ka
      ; b↓ = ty↓ b kb
      ; kγ! = conKind γ kγ
      ; ka! = tyKind a ka
      ; ka₁! = getTy₁-kind γ a kγ ka ka₁
      ; kb! = tyKind b kb
      ; kb₁! = getTy₁-kind (▷ γ a) b
          (▷-Data.k▷ (▷-data γ a kγ ka ka₁)) kb kb₁
      ; κσ = mk≡↓ l↓ tt* refl
      }
      where
      σ↓ : σ γ a b ↓
      σ↓ = ∧i con↓ γ kγ ,
          ∧i ty↓ a ka ,
          ∧i ty↓ b kb ,
          ∧i conKind γ kγ ,
          ∧i tyKind a ka ,
          ∧i getTy₁-kind γ a kγ ka ka₁ ,
          ∧i tyKind b kb ,
          ∧i getTy₁-kind (▷ γ a) b
            (▷-Data.k▷ (▷-data γ a kγ ka ka₁)) kb kb₁ ,
          tt*
      l↓ : [ σ γ a b ] ↓
      l↓ = ∧i tt* , σ↓

    σ-observable : ∀ γ a b
      → W.Observable obsStr (σ γ a b)
      → [ σ γ a b ] ≡ tʰ
    σ-observable γ a b (W.tyᵒ kσ) = kσ
    σ-observable γ a b (W.conᵒ kσ) = ⊥e (cʰ≢tʰ (trans (sym kσ) kt))
      where
      σ↓ : σ γ a b ↓
      σ↓ = []⁻ (σ γ a b) (transp↓⁻ kσ tt*)
      kt : [ σ γ a b ] ≡ tʰ
      kt = mk≡↓ (∧i tt* , σ↓) tt* (kσ₀
        (γ ! σ↓ .∧e₁)
        (a ! σ↓ .∧e₂ .∧e₁)
        (b ! σ↓ .∧e₂ .∧e₂ .∧e₁)
         (σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁)
         (σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁)
         (σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁)
        (σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁)
        (σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁))


  -- Equations
  module _ where
    σ▷₀ : (γ a b : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → (kb : [ b ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b kb ≡ ▷₀ γ a kγ ka a₁)
      → ▷₀ (▷₀ γ a kγ ka a₁) b (k▷₀ γ a kγ ka a₁) kb b₁
      ≡ ▷₀ γ (σ₀ γ a b kγ ka a₁ kb b₁) kγ (kσ₀ γ a b kγ ka a₁ kb b₁) (σ₁₀ γ a b kγ ka a₁ kb b₁)
    σ▷₀ (con γ) (ty a) (ty b) kγ ka a₁ kb b₁ =
      cong con
        (MA.σ▷ (Con₀ (con γ) kγ)
              (Ty₀ (ty a) ka)
              (Ty₀ (ty b) kb)
              (Ty₀₁ (con γ) (ty a) kγ ka a₁)
              (trans (Ty₀₁ (▷₀ (con γ) (ty a) kγ ka a₁) (ty b) (k▷₀ (con γ) (ty a) kγ ka a₁) kb b₁)
                      (Con₀-▷₀ (con γ) (ty a) kγ ka a₁)))

    σπ₀ : (γ a b d : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → (kb : [ b ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b kb ≡ ▷₀ γ a kγ ka a₁)
      → (kd : [ d ]₀ ≡ t̂)
      → (d₁ : ty₁₀ d kd ≡ ▷₀ (▷₀ γ a kγ ka a₁) b (k▷₀ γ a kγ ka a₁) kb b₁)
      → π₀ γ a (π₀ (▷₀ γ a kγ ka a₁) b d (k▷₀ γ a kγ ka a₁) kb b₁ kd d₁)
          kγ ka a₁ (kπ₀ (▷₀ γ a kγ ka a₁) b d (k▷₀ γ a kγ ka a₁) kb b₁ kd d₁)
          (π₁₀ (▷₀ γ a kγ ka a₁) b d (k▷₀ γ a kγ ka a₁) kb b₁ kd d₁)
        ≡ π₀ γ (σ₀ γ a b kγ ka a₁ kb b₁) d
          kγ (kσ₀ γ a b kγ ka a₁ kb b₁) (σ₁₀ γ a b kγ ka a₁ kb b₁)
          kd
          (trans d₁ (σ▷₀ γ a b kγ ka a₁ kb b₁))
    σπ₀ (con γ) (ty a) (ty b) (ty d) kγ ka a₁ kb b₁ kd d₁ =
      cong ty
        (MA.σπ (Con₀ (con γ) kγ)
              (Ty₀ (ty a) ka)
              (Ty₀ (ty b) kb)
              (Ty₀ (ty d) kd)
              (Ty₀₁ (con γ) (ty a) kγ ka a₁)
              (trans (Ty₀₁ (▷₀ (con γ) (ty a) kγ ka a₁) (ty b) (k▷₀ (con γ) (ty a) kγ ka a₁) kb b₁)
                      (Con₀-▷₀ (con γ) (ty a) kγ ka a₁))
              (Ty₀₁ (▷₀ (▷₀ (con γ) (ty a) kγ ka a₁) (ty b) (k▷₀ (con γ) (ty a) kγ ka a₁) kb b₁) (ty d)
                    (k▷₀ (▷₀ (con γ) (ty a) kγ ka a₁) (ty b) (k▷₀ (con γ) (ty a) kγ ka a₁) kb b₁) kd d₁))

  

  σ▷ : (γ a b : CT)
    → [ γ ] ≡ cʰ
    → [ a ] ≡ tʰ
    → ty₁ a ≡ γ
    → [ b ] ≡ tʰ
    → ty₁ b ≡ ▷ γ a
    → ▷ (▷ γ a) b ≡ ▷ γ (σ γ a b)
  σ▷ γ a b kγ ka ka₁ kb kb₁ = mk≡↓ pq qq val≡
    where
    s = σ-data γ a b kγ ka ka₁ kb kb₁
    kδ = ▷-Data.k▷ (▷-data γ a kγ ka ka₁)
    qq : ▷ γ (σ γ a b) ↓
    qq = ∧i con↓ γ kγ ,
         ∧i ty↓ (σ γ a b) (σ-Data.κσ s) ,
         ∧i conKind γ kγ ,
         ∧i tyKind (σ γ a b) (σ-Data.κσ s) ,
         ∧i getTy₁-kind γ (σ γ a b) kγ (σ-Data.κσ s) (σ-Data.σ-ty₁ s) ,
         tt*
    pq : ▷ (▷ γ a) b ↓
    pq = ∧i con↓ (▷ γ a) kδ ,
         ∧i ty↓ b kb ,
         ∧i conKind (▷ γ a) kδ ,
         ∧i tyKind b kb ,
         ∧i getTy₁-kind (▷ γ a) b kδ kb kb₁ ,
         tt*
    val≡ : ▷ (▷ γ a) b ! pq ≡ ▷ γ (σ γ a b) ! qq
    val≡ = σ▷₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!
      where
      γ! = γ ! con↓ γ kγ
      a! = a ! ty↓ a ka
      b! = b ! ty↓ b kb
      kγ! = conKind γ kγ
      ka! = tyKind a ka
      ka₁! = getTy₁-kind γ a kγ ka ka₁
      kb! = tyKind b kb
      kb₁! = getTy₁-kind (▷ γ a) b kδ kb kb₁

  σπ : (γ a b d : CT)
    → [ γ ] ≡ cʰ
    → [ a ] ≡ tʰ
    → ty₁ a ≡ γ
    → [ b ] ≡ tʰ
    → ty₁ b ≡ ▷ γ a
    → [ d ] ≡ tʰ
    → ty₁ d ≡ ▷ (▷ γ a) b
    → π γ a (π (▷ γ a) b d) ≡ π γ (σ γ a b) d
  σπ γ a b d kγ ka ka₁ kb kb₁ kd kd₁ = mk≡↓ pq qq val≡
    where
    s : σ-Data γ a b
    s = σ-data γ a b kγ ka ka₁ kb kb₁
    kδ : [ ▷ γ a ] ≡ cʰ
    kδ = ▷-Data.k▷ (▷-data γ a kγ ka ka₁)
    kε : [ ▷ (▷ γ a) b ] ≡ cʰ
    kε = ▷-Data.k▷ (▷-data (▷ γ a) b kδ kb kb₁)
    kπ' : [ π (▷ γ a) b d ] ≡ tʰ
    kπ' = π-Data.kπ (π-data (▷ γ a) b d kδ kb kb₁ kd kd₁)
    π₁' : ty₁ (π (▷ γ a) b d) ≡ ▷ γ a
    π₁' = π-Data.π-ty₁ (π-view (▷ γ a) b d kπ')
    k▷s : [ ▷ γ (σ γ a b) ] ≡ cʰ
    k▷s = ▷-Data.k▷
      (▷-data γ (σ γ a b) kγ (σ-Data.κσ s) (σ-Data.σ-ty₁ s))
    qq : π γ (σ γ a b) d ↓
    qq = ∧i con↓ γ kγ ,
         ∧i ty↓ (σ γ a b) (σ-Data.κσ s) ,
         ∧i ty↓ d kd ,
         ∧i conKind γ kγ ,
         ∧i tyKind (σ γ a b) (σ-Data.κσ s) ,
         ∧i getTy₁-kind γ (σ γ a b) kγ (σ-Data.κσ s) (σ-Data.σ-ty₁ s) ,
         ∧i tyKind d kd ,
         ∧i getTy₁-kind (▷ γ (σ γ a b)) d k▷s kd
           (substp (λ x → ty₁ d ≡ x) (σ▷ γ a b kγ ka ka₁ kb kb₁) kd₁) ,
         tt*
    pq : π γ a (π (▷ γ a) b d) ↓
    pq = ∧i con↓ γ kγ ,
         ∧i ty↓ a ka ,
         ∧i ty↓ (π (▷ γ a) b d) kπ' ,
         ∧i conKind γ kγ ,
         ∧i tyKind a ka ,
         ∧i getTy₁-kind γ a kγ ka ka₁ ,
         ∧i tyKind (π (▷ γ a) b d) kπ' ,
         ∧i getTy₁-kind (▷ γ a) (π (▷ γ a) b d) kδ kπ' π₁' ,
         tt*
    val≡ : π γ a (π (▷ γ a) b d) ! pq ≡ π γ (σ γ a b) d ! qq
    val≡ = σπ₀ (γ ! con↓ γ kγ) (a ! ty↓ a ka) (b ! ty↓ b kb) (d ! ty↓ d kd)
      (conKind γ kγ) (tyKind a ka) (getTy₁-kind γ a kγ ka ka₁)
      (tyKind b kb) (getTy₁-kind (▷ γ a) b kδ kb kb₁)
      (tyKind d kd) (getTy₁-kind (▷ (▷ γ a) b) d kε kd kd₁)

  wa : W.Algebra (lsuc ℓA)
  wa = record
    { CT = CT
    ; [_] = [_]
    ; k̂ = kʰ
    ; ĉ = cʰ
    ; t̂ = tʰ
    ; kk̂ = kk̂
    ; kĉ = kĉ
    ; kt̂ = kt̂
    ; ty₁ = ty₁
    ; kty₁ = kty₁
    ; kty₁-a = kty₁-a
    ; ∙ = ∙
    ; k∙ = ∙-Data.k∙ ∙-data
    ; ▷ = ▷
    ; k▷ = λ γ a kγ ka ka₁ → ▷-Data.k▷ (▷-data γ a kγ ka ka₁)
    ; ▷-γ = λ γ a k▷ → ▷-Data.kγ (▷-view γ a k▷)
    ; ▷-a = λ γ a k▷ → ▷-Data.ka (▷-view γ a k▷)
    ; ▷-a₁ = λ γ a k▷ → ▷-Data.ka₁ (▷-view γ a k▷)
    ; u = u
    ; ku = λ γ kγ → u-Data.ku (u-data γ kγ)
    ; u₁ = λ γ kγ → u-Data.ku₁ (u-data γ kγ)
    ; u-γ = λ γ ku' → u-Data.kγ (u-view γ ku')
    ; π = π
    ; kπ = λ γ a b kγ ka ka₁ kb kb₁ →
         π-Data.kπ (π-data γ a b kγ ka ka₁ kb kb₁)
    ; π₁ = λ γ a b kπ → π-Data.π-ty₁ (π-view γ a b kπ)
    ; π-γ = λ γ a b kπ → π-Data.kγ (π-view γ a b kπ)
    ; π-a = λ γ a b kπ → π-Data.ka (π-view γ a b kπ)
    ; π-a₁ = λ γ a b kπ → π-Data.ka₁ (π-view γ a b kπ)
    ; π-b = λ γ a b kπ → π-Data.kb (π-view γ a b kπ)
    ; π-b₁ = λ γ a b kπ → π-Data.kb₁ (π-view γ a b kπ)
    ; π∞ = π∞
    ; kπ∞ = λ γ X b kγ kb b₁ →
         π∞-Data.kπ∞ (π∞-view γ X b (kπ∞ γ X b kγ kb b₁))
    ; π∞₁ = λ γ X b kπ∞ →
         π∞-Data.π∞-ty₁ (π∞-view γ X b kπ∞)
    ; π∞-γ = λ γ X b kπ∞ → π∞-Data.kγ (π∞-view γ X b kπ∞)
    ; π∞-b = λ γ X b kπ∞ → π∞-Data.kb (π∞-view γ X b kπ∞)
    ; π∞-b₁ = λ γ X b kπ∞ → π∞-Data.kb₁ (π∞-view γ X b kπ∞)
    ; σ = σ
    ; kσ = λ γ a b kγ ka ka₁ kb kb₁ →
         σ-Data.κσ (σ-data γ a b kγ ka ka₁ kb kb₁)
    ; σ₁ = λ γ a b kσ → σ-Data.σ-ty₁ (σ-view γ a b kσ)
    ; σ-γ = λ γ a b kσ → σ-Data.kγ (σ-view γ a b kσ)
    ; σ-a = λ γ a b kσ → σ-Data.ka (σ-view γ a b kσ)
    ; σ-a₁ = λ γ a b kσ → σ-Data.ka₁ (σ-view γ a b kσ)
    ; σ-b = λ γ a b kσ → σ-Data.kb (σ-view γ a b kσ)
    ; σ-b₁ = λ γ a b kσ → σ-Data.kb₁ (σ-view γ a b kσ)
    ; σ▷ = σ▷
    ; σπ = σπ
    }

G₀ : M.Algebra ℓA → W.Algebra (lsuc ℓA)
G₀ da = G₀.wa da

module G₁ {ℓA} {A B : M.Algebra ℓA} (f : M.Hom A B) where
  open ≡
  module A = M.Algebra A
  module B = M.Algebra B
  module GA = G₀ A
  module GB = G₀ B
  module f = M.Hom f

  θ₀ : GA.Atom → GB.Atom
  θ₀ (GA.con γ) = GB.con (f.conᴿ γ)
  θ₀ (GA.ty a) = GB.ty (f.tyᴿ a)
  θ₀ GA.k̂ = GB.k̂
  θ₀ GA.ĉ = GB.ĉ
  θ₀ GA.t̂ = GB.t̂

  θ : GA.CT → GB.CT
  θ = map θ₀

  [_]₀ : ∀ x → θ₀ (GA.[ x ]₀) ≡ GB.[ θ₀ x ]₀
  [ GA.con γ ]₀ = ≡.refl
  [ GA.ty a ]₀ = ≡.refl
  [ GA.k̂ ]₀ = ≡.refl
  [ GA.ĉ ]₀ = ≡.refl
  [ GA.t̂ ]₀ = ≡.refl

  [_] : ∀ (x : GA.CT) → θ (GA.[ x ]) ≡ GB.[ θ x ]
  [ P ⊢ x ] = GB.mkCT≡ (λ p → p) (λ p → p) λ p q → [ x (p .∧e₂ .∧e₂) ]₀

  θ-kĉ : (γ : GA.Atom) → GA.[ γ ]₀ ≡ GA.ĉ → GB.[ θ₀ γ ]₀ ≡ GB.ĉ
  θ-kĉ γ kγ = ≡.trans (≡.sym [ γ ]₀) (≡.cong θ₀ kγ)

  θ-kt̂ : (a : GA.Atom) → GA.[ a ]₀ ≡ GA.t̂ → GB.[ θ₀ a ]₀ ≡ GB.t̂
  θ-kt̂ a ka = ≡.trans (≡.sym [ a ]₀) (≡.cong θ₀ ka)

  ty₁₀ : ∀ a → (ka : GA.[ a ]₀ ≡ GA.t̂) → θ₀ (GA.ty₁₀ a ka) ≡ GB.ty₁₀ (θ₀ a) (θ-kt̂ a ka)
  ty₁₀ (GA.ty a) ≡.refl = ≡.cong GB.con (≡.sym (f.ty₁ᴿ a))

  θ⁻-ka : (a : GA.Atom) → GB.[ θ₀ a ]₀ ≡ GB.t̂ → GA.[ a ]₀ ≡ GA.t̂
  θ⁻-ka (GA.ty a) kθa = refl

  ty₁ : ∀ x → θ (GA.ty₁ x) ≡ GB.ty₁ (θ x)
  ty₁ x* = mk≡ p q r
    where
    p : θ (GA.ty₁ x*) ↓ → GB.ty₁ (θ x*) ↓
    p (∧i tt* , ∧i x↓ , ∧i kx , tt*) =
      ∧i ∧i tt* , x↓ , ∧i θ-kt̂ (x* ! x↓) kx , tt*
    q : GB.ty₁ (θ x*) ↓ → θ (GA.ty₁ x*) ↓
    q (∧i ∧i tt* , x↓ , ∧i kθx , tt*) =
      ∧i tt* , ∧i x↓ , ∧i θ⁻-ka (x* ! x↓) kθx , tt*
    r : ∀ l↓ r↓ → θ (GA.ty₁ x*) ! l↓ ≡ GB.ty₁ (θ x*) ! r↓
    r (∧i tt* , ∧i x↓ , ∧i kx , tt*)
      (∧i ∧i tt* , x↓' , ∧i kθx , tt*) = ty₁₀ (x* ! x↓) kx

  θ-kt̂₁ : (γ a : GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (ka : GA.[ a ]₀ ≡ GA.t̂)
    → GA.ty₁₀ a ka ≡ γ
    → GB.ty₁₀ (θ₀ a) (θ-kt̂ a ka) ≡ θ₀ γ
  θ-kt̂₁ γ a kγ ka ka₁ = trans (sym (ty₁₀ a ka)) (≡.cong θ₀ ka₁)

  θ-▷₀ : (γ a : GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (ka : GA.[ a ]₀ ≡ GA.t̂)
    → (ka₁ : GA.ty₁₀ a ka ≡ γ)
    → θ₀ (GA.▷₀ γ a kγ ka ka₁)
    ≡ GB.▷₀ (θ₀ γ) (θ₀ a) (θ-kĉ γ kγ) (θ-kt̂ a ka) (θ-kt̂₁ γ a kγ ka ka₁)
  θ-▷₀ (GA.con γ) (GA.ty a) ≡.refl ≡.refl ka₁ = ≡.cong GB.con (f.▷ᴿ γ a (GA.con-inj ka₁))

  θ-kt̂▷₁ : (γ a b : GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (ka : GA.[ a ]₀ ≡ GA.t̂)
    → (ka₁ : GA.ty₁₀ a ka ≡ γ)
    → (kb : GA.[ b ]₀ ≡ GA.t̂)
    → GA.ty₁₀ b kb ≡ GA.▷₀ γ a kγ ka ka₁
    → GB.ty₁₀ (θ₀ b) (θ-kt̂ b kb)
      ≡ GB.▷₀ (θ₀ γ) (θ₀ a) (θ-kĉ γ kγ) (θ-kt̂ a ka) (θ-kt̂₁ γ a kγ ka ka₁)
  θ-kt̂▷₁ γ a b kγ ka ka₁ kb kb₁ =
    trans (sym (ty₁₀ b kb)) (trans (≡.cong θ₀ kb₁) (θ-▷₀ γ a kγ ka ka₁))

  θ-u₀ : (γ : GA.Atom) (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → θ₀ (GA.u₀ γ kγ) ≡ GB.u₀ (θ₀ γ) (θ-kĉ γ kγ)
  θ-u₀ (GA.con γ) kγ = ≡.cong GB.ty (f.uᴿ γ)

  θ-π₀ : (γ a b : GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (ka : GA.[ a ]₀ ≡ GA.t̂)
    → (ka₁ : GA.ty₁₀ a ka ≡ γ)
    → (kb : GA.[ b ]₀ ≡ GA.t̂)
    → (kb₁ : GA.ty₁₀ b kb ≡ GA.▷₀ γ a kγ ka ka₁)
    → θ₀ (GA.π₀ γ a b kγ ka ka₁ kb kb₁)
    ≡ GB.π₀ (θ₀ γ) (θ₀ a) (θ₀ b)
         (θ-kĉ γ kγ) (θ-kt̂ a ka) (θ-kt̂₁ γ a kγ ka ka₁)
         (θ-kt̂ b kb) (θ-kt̂▷₁ γ a b kγ ka ka₁ kb kb₁)
  θ-π₀ (GA.con γ) (GA.ty a) (GA.ty b) kγ ka ka₁ kb kb₁ =
    ≡.cong GB.ty
       (f.πᴿ γ a b
         (GA.con-inj ka₁)
         (GA.con-inj kb₁))

  θ-π∞₀ : (γ : GA.Atom) (X : Set) (b : X → GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (kb : ∀ x → GA.[ b x ]₀ ≡ GA.t̂)
    → (b₁ : ∀ x → GA.ty₁₀ (b x) (kb x) ≡ γ)
    → θ₀ (GA.π∞₀ γ X b kγ kb b₁)
    ≡ GB.π∞₀ (θ₀ γ) X
        (λ x → θ₀ (b x) )
        (θ-kĉ γ kγ)
        (λ x → θ-kt̂ (b x) (kb x))
        λ x → θ-kt̂₁ γ (b x) kγ (kb x) (b₁ x)
  θ-π∞₀ (GA.con γ) X b kγ kb b₁ =
    θ₀ (GA.π∞₀ (GA.con γ) X b kγ kb b₁)
      ≡⟨ refl ⟩
    GB.ty (f.tyᴿ (GA.MA.π∞ (GA.Con₀ (GA.con γ) kγ) X (λ x → GA.Ty₀ (b x) (kb x))
                (λ x → GA.Ty₀₁ (GA.con γ) (b x) kγ (kb x) (b₁ x))))
      ≡⟨ cong GB.ty (f.π∞ᴿ (GA.Con₀ (GA.con γ) kγ) X (λ x → GA.Ty₀ (b x) (kb x)) λ x → GA.Ty₀₁ (GA.con γ) (b x) kγ (kb x) (b₁ x)) ⟩
    GB.ty (GB.MA.π∞ (f.conᴿ (GA.Con₀ (GA.con γ) kγ)) X
            (λ x → f.tyᴿ (GA.Ty₀ (b x) (kb x)))
            (λ x →
               trans (f.ty₁ᴿ (GA.Ty₀ (b x) (kb x)))
               (cong f.conᴿ (GA.Ty₀₁ (GA.con γ) (b x) kγ (kb x) (b₁ x)))))
      ≡⟨ cong GB.ty
          (dcongsp
            (B.π∞ (GB.Con₀ (θ₀ (GA.con γ)) (θ-kĉ (GA.con γ) kγ)) X)
            (funExt (λ x → ty₀ (b x) (kb x)))) ⟩
    GB.ty (GB.MA.π∞ (GB.Con₀ (θ₀ (GA.con γ)) (θ-kĉ (GA.con γ) kγ)) X
            (λ x → GB.Ty₀ (θ₀ (b x)) (θ-kt̂ (b x) (kb x)))
            (λ x →
               GB.Ty₀₁ (θ₀ (GA.con γ)) (θ₀ (b x)) (θ-kĉ (GA.con γ) kγ)
               (θ-kt̂ (b x) (kb x)) (θ-kt̂₁ (GA.con γ) (b x) kγ (kb x) (b₁ x))))
      ≡⟨ refl ⟩
    GB.π∞₀ (θ₀ (GA.con γ)) X
        (λ x → θ₀ (b x) )
        (θ-kĉ (GA.con γ) kγ)
        (λ x → θ-kt̂ (b x) (kb x))
        (λ x → θ-kt̂₁ (GA.con γ) (b x) kγ (kb x) (b₁ x)) ∎
    where
    open ≡-Reasoning
    ty-Ty₀A : (a : GA.Atom) (ka : GA.[ a ]₀ ≡ GA.t̂)
      → GA.ty (GA.Ty₀ a ka) ≡ a
    ty-Ty₀A (GA.ty a) ≡.refl = ≡.refl

    ty-Ty₀B : (a : GB.Atom) (ka : GB.[ a ]₀ ≡ GB.t̂)
      → GB.ty (GB.Ty₀ a ka) ≡ a
    ty-Ty₀B (GB.ty a) ≡.refl = ≡.refl

    ty₀ : (a : GA.Atom) (ka : GA.[ a ]₀ ≡ GA.t̂)
      → f.tyᴿ (GA.Ty₀ a ka)
      ≡ GB.Ty₀ (θ₀ a) (θ-kt̂ a ka)
    ty₀ a ka = GB.ty-inj
      (trans
        (cong θ₀ (ty-Ty₀A a ka))
        (sym (ty-Ty₀B (θ₀ a) (θ-kt̂ a ka))))

  θ-σ₀ : (γ a b : GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (ka : GA.[ a ]₀ ≡ GA.t̂)
    → (ka₁ : GA.ty₁₀ a ka ≡ γ)
    → (kb : GA.[ b ]₀ ≡ GA.t̂)
    → (kb₁ : GA.ty₁₀ b kb ≡ GA.▷₀ γ a kγ ka ka₁)
    → θ₀ (GA.σ₀ γ a b kγ ka ka₁ kb kb₁)
    ≡ GB.σ₀ (θ₀ γ) (θ₀ a) (θ₀ b)
         (θ-kĉ γ kγ) (θ-kt̂ a ka) (θ-kt̂₁ γ a kγ ka ka₁)
         (θ-kt̂ b kb) (θ-kt̂▷₁ γ a b kγ ka ka₁ kb kb₁)
  θ-σ₀ (GA.con γ) (GA.ty a) (GA.ty b) kγ ka ka₁ kb kb₁ =
    ≡.cong GB.ty
       (f.σᴿ γ a b
         (GA.con-inj ka₁)
         (GA.con-inj kb₁))

  k̂ : θ GA.kʰ ≡ GB.kʰ
  k̂ = mk≡↓ (∧i tt* , tt*) tt* ≡.refl

  ĉ : θ GA.cʰ ≡ GB.cʰ
  ĉ = mk≡↓ (∧i tt* , tt*) tt* ≡.refl

  t̂ : θ GA.tʰ ≡ GB.tʰ
  t̂ = mk≡↓ (∧i tt* , tt*) tt* ≡.refl

  ∙ : θ GA.∙ ≡ GB.∙
  ∙ = mk≡↓ (∧i tt* , tt*) tt* (≡.cong GB.con f.∙ᴿ)

  ▷-obs : (γ a : GA.CT) → W.Observable GA.obsStr (GA.▷ γ a)
    → GA.[ GA.▷ γ a ] ≡ GA.cʰ
  ▷-obs γ a (W.conᵒ k) = k
  ▷-obs γ a (W.tyᵒ k) = GA.▷-observable γ a (W.tyᵒ k)

  u-obs : (γ : GA.CT) → W.Observable GA.obsStr (GA.u γ)
    → GA.[ GA.u γ ] ≡ GA.tʰ
  u-obs γ (W.conᵒ k) = GA.u-observable γ (W.conᵒ k)
  u-obs γ (W.tyᵒ k) = k

  π-obs : (γ a b : GA.CT) → W.Observable GA.obsStr (GA.π γ a b)
    → GA.[ GA.π γ a b ] ≡ GA.tʰ
  π-obs γ a b (W.conᵒ k) = GA.π-observable γ a b (W.conᵒ k)
  π-obs γ a b (W.tyᵒ k) = k

  σ-obs : (γ a b : GA.CT) → W.Observable GA.obsStr (GA.σ γ a b)
    → GA.[ GA.σ γ a b ] ≡ GA.tʰ
  σ-obs γ a b (W.conᵒ k) = GA.σ-observable γ a b (W.conᵒ k)
  σ-obs γ a b (W.tyᵒ k) = k

  π∞-obs : (γ : GA.CT) (X : Set) (b : X → GA.CT)
    → W.Observable GA.obsStr (GA.π∞ γ X b)
    → GA.[ GA.π∞ γ X b ] ≡ GA.tʰ
  π∞-obs γ X b (W.conᵒ k) = GA.π∞-observable γ X b (W.conᵒ k)
  π∞-obs γ X b (W.tyᵒ k) = k

  ▷ : ∀ (γ : GA.CT) (a : GA.CT)
    → W.Observable GA.obsStr (GA.▷ γ a)
    → θ (GA.▷ γ a) ≡ GB.▷ (θ γ) (θ a)
  ▷ γʰ aʰ observable =
    θ (GA.▷ γʰ aʰ)
      ≡⟨ cong θ (cong₂ GA.▷ γ≡return a≡return) ⟩
    θ (GA.▷ (return γ!) (return a!))
      ≡⟨ cong θ (GA.▷≡return γ! a! kγ! ka! ka₁!) ⟩
    θ (return (GA.▷₀ γ! a! kγ! ka! ka₁!))
      ≡⟨ map-beta θ₀ (GA.▷₀ γ! a! kγ! ka! ka₁!) ⟩
    return (θ₀ (GA.▷₀ γ! a! kγ! ka! ka₁!))
      ≡⟨ cong return (θ-▷₀ γ! a! kγ! ka! ka₁!) ⟩
    return (GB.▷₀ (θ₀ γ!) (θ₀ a!)
      (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!))
      ≡⟨ sym (GB.▷≡return (θ₀ γ!) (θ₀ a!)
        (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!)) ⟩
    GB.▷ (return (θ₀ γ!)) (return (θ₀ a!))
      ≡⟨ cong₂ GB.▷ (sym θγ≡return) (sym θa≡return) ⟩
    GB.▷ (θ γʰ) (θ aʰ) ∎
    where
    open ≡-Reasoning
    k▷ = ▷-obs γʰ aʰ observable
    d = GA.▷-view γʰ aʰ k▷
    γ! : GA.Atom
    γ! = GA.▷-Data.γ! d
    a! : GA.Atom
    a! = GA.▷-Data.a! d
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.▷-Data.kγ! d
    ka! : GA.[ a! ]₀ ≡ GA.t̂
    ka! = GA.▷-Data.ka! d
    ka₁! : GA.ty₁₀ a! ka! ≡ γ!
    ka₁! = GA.▷-Data.ka₁! d
    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.▷-Data.γ↓ d)
    a≡return : aʰ ≡ return a!
    a≡return = x↓→return aʰ (GA.▷-Data.a↓ d)
    θγ≡return : θ γʰ ≡ return (θ₀ γ!)
    θγ≡return = trans (cong θ γ≡return) (map-beta θ₀ γ!)
    θa≡return : θ aʰ ≡ return (θ₀ a!)
    θa≡return = trans (cong θ a≡return) (map-beta θ₀ a!)

  u : ∀ (γ : GA.CT)
    → W.Observable GA.obsStr (GA.u γ)
    → θ (GA.u γ) ≡ GB.u (θ γ)
  u γʰ observable =
    θ (GA.u γʰ)
      ≡⟨ cong (λ γ → θ (GA.u γ)) γ≡return ⟩
    θ (GA.u (return γ!))
      ≡⟨ cong θ (GA.u≡return γ! kγ!) ⟩
    θ (return (GA.u₀ γ! kγ!))
      ≡⟨ map-beta θ₀ (GA.u₀ γ! kγ!) ⟩
    return (θ₀ (GA.u₀ γ! kγ!))
      ≡⟨ cong return (θ-u₀ γ! kγ!) ⟩
    return (GB.u₀ (θ₀ γ!) (θ-kĉ γ! kγ!))
      ≡⟨ sym (GB.u≡return (θ₀ γ!) (θ-kĉ γ! kγ!)) ⟩
    GB.u (return (θ₀ γ!))
      ≡⟨ cong GB.u (sym θγ≡return) ⟩
    GB.u (θ γʰ) ∎
    where
    open ≡-Reasoning
    ku = u-obs γʰ observable
    d = GA.u-view γʰ ku
    γ! : GA.Atom
    γ! = GA.u-Data.γ! d
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.u-Data.kγ! d
    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.u-Data.γ↓ d)
    θγ≡return : θ γʰ ≡ return (θ₀ γ!)
    θγ≡return = trans (cong θ γ≡return) (map-beta θ₀ γ!)

  π : ∀ (γ : GA.CT) (a : GA.CT) (b : GA.CT)
    → W.Observable GA.obsStr (GA.π γ a b)
    → θ (GA.π γ a b) ≡ GB.π (θ γ) (θ a) (θ b)
  π γʰ aʰ bʰ observable =
    θ (GA.π γʰ aʰ bʰ)
      ≡⟨ cong θ (cong₃ GA.π γ≡return a≡return b≡return) ⟩
    θ (GA.π (return γ!) (return a!) (return b!))
      ≡⟨ cong θ (GA.π≡return γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    θ (return (GA.π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
      ≡⟨ map-beta θ₀ (GA.π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    return (θ₀ (GA.π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
      ≡⟨ cong return (θ-π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    return (GB.π₀ (θ₀ γ!) (θ₀ a!) (θ₀ b!)
      (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!)
      (θ-kt̂ b! kb!) (θ-kt̂▷₁ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
      ≡⟨ sym (GB.π≡return (θ₀ γ!) (θ₀ a!) (θ₀ b!)
        (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!)
        (θ-kt̂ b! kb!) (θ-kt̂▷₁ γ! a! b! kγ! ka! ka₁! kb! kb₁!)) ⟩
    GB.π (return (θ₀ γ!)) (return (θ₀ a!)) (return (θ₀ b!))
      ≡⟨ cong₃ GB.π (sym θγ≡return) (sym θa≡return) (sym θb≡return) ⟩
    GB.π (θ γʰ) (θ aʰ) (θ bʰ) ∎
    where
    open ≡-Reasoning
    kπ = π-obs γʰ aʰ bʰ observable
    d = GA.π-view γʰ aʰ bʰ kπ
    kγ = GA.π-Data.kγ d
    ka = GA.π-Data.ka d
    ka₁ = GA.π-Data.ka₁ d
    kb = GA.π-Data.kb d
    kb₁ = GA.π-Data.kb₁ d
    γ! : GA.Atom
    γ! = GA.π-Data.γ! d
    a! : GA.Atom
    a! = GA.π-Data.a! d
    b! : GA.Atom
    b! = GA.π-Data.b! d
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.π-Data.kγ! d
    ka! : GA.[ a! ]₀ ≡ GA.t̂
    ka! = GA.π-Data.ka! d
    ka₁! : GA.ty₁₀ a! ka! ≡ γ!
    ka₁! = GA.π-Data.ka₁! d
    kb! : GA.[ b! ]₀ ≡ GA.t̂
    kb! = GA.π-Data.kb! d
    kδ = GA.▷-Data.k▷ (GA.▷-data γʰ aʰ kγ ka ka₁)
    kb₁! : GA.ty₁₀ b! kb! ≡ GA.▷₀ γ! a! kγ! ka! ka₁!
    kb₁! = GA.π-Data.kb₁! d
    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.π-Data.γ↓ d)
    a≡return : aʰ ≡ return a!
    a≡return = x↓→return aʰ (GA.π-Data.a↓ d)
    b≡return : bʰ ≡ return b!
    b≡return = x↓→return bʰ (GA.π-Data.b↓ d)
    θγ≡return : θ γʰ ≡ return (θ₀ γ!)
    θγ≡return = trans (cong θ γ≡return) (map-beta θ₀ γ!)
    θa≡return : θ aʰ ≡ return (θ₀ a!)
    θa≡return = trans (cong θ a≡return) (map-beta θ₀ a!)
    θb≡return : θ bʰ ≡ return (θ₀ b!)
    θb≡return = trans (cong θ b≡return) (map-beta θ₀ b!)

  π∞ : ∀ (γ : GA.CT) (X : Set) (b : X → GA.CT)
    → W.Observable GA.obsStr (GA.π∞ γ X b)
    → θ (GA.π∞ γ X b) ≡ GB.π∞ (θ γ) X (λ x → θ (b x))
  π∞ γʰ X bʰ observable =
    θ (GA.π∞ γʰ X bʰ)
      ≡⟨ cong (λ γ → θ (GA.π∞ γ X bʰ)) γ≡return ⟩
    θ (GA.π∞ (return γ!) X bʰ)
      ≡⟨ cong (θ ∘ GA.π∞ (return γ!) X) b≡return ⟩
    θ (GA.π∞ (return γ!) X (λ x → return (b! x)))
      ≡⟨ cong θ (GA.π∞≡return γ! X b! kγ! kb! kb₁!) ⟩
    θ (return (GA.π∞₀ γ! X b! kγ! kb! kb₁!))
      ≡⟨ map-beta θ₀ (GA.π∞₀ γ! X b! kγ! kb! kb₁!) ⟩
    return (θ₀ (GA.π∞₀ γ! X b! kγ! kb! kb₁!))
      ≡⟨ cong return (θ-π∞₀ γ! X b! kγ! kb! kb₁!) ⟩
    return (GB.π∞₀ (θ₀ γ!) X (λ x → θ₀ (b! x))
      (θ-kĉ γ! kγ!) (λ x → θ-kt̂ (b! x) (kb! x))
      (λ x → θ-kt̂₁ γ! (b! x) kγ! (kb! x) (kb₁! x)))
      ≡⟨ sym (GB.π∞≡return (θ₀ γ!) X (λ x → θ₀ (b! x))
        (θ-kĉ γ! kγ!) (λ x → θ-kt̂ (b! x) (kb! x))
        (λ x → θ-kt̂₁ γ! (b! x) kγ! (kb! x) (kb₁! x))) ⟩
    GB.π∞ (return (θ₀ γ!)) X (λ x → return (θ₀ (b! x)))
      ≡⟨ cong (GB.π∞ (return (θ₀ γ!)) X) (sym θb≡return) ⟩
    GB.π∞ (return (θ₀ γ!)) X (λ x → θ (bʰ x))
      ≡⟨ cong (λ γ → GB.π∞ γ X (λ x → θ (bʰ x))) (sym θγ≡return) ⟩
    GB.π∞ (θ γʰ) X (λ x → θ (bʰ x)) ∎
    where
    open ≡-Reasoning
    kπ∞ = π∞-obs γʰ X bʰ observable
    d = GA.π∞-view γʰ X bʰ kπ∞
    γ! : GA.Atom
    γ! = GA.π∞-Data.γ! d
    b! : X → GA.Atom
    b! = GA.π∞-Data.b! d
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.π∞-Data.kγ! d
    kb! : ∀ x → GA.[ b! x ]₀ ≡ GA.t̂
    kb! = GA.π∞-Data.kb! d
    kb₁! : ∀ x → GA.ty₁₀ (b! x) (kb! x) ≡ γ!
    kb₁! = GA.π∞-Data.kb₁! d
    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.π∞-Data.γ↓ d)
    b≡return : bʰ ≡ (λ x → return (b! x))
    b≡return = funExt λ x → x↓→return (bʰ x) (GA.π∞-Data.b↓ d x)
    θγ≡return : θ γʰ ≡ return (θ₀ γ!)
    θγ≡return = trans (cong θ γ≡return) (map-beta θ₀ γ!)
    θb≡return : (λ x → θ (bʰ x)) ≡ (λ x → return (θ₀ (b! x)))
    θb≡return = funExt λ x →
      trans (cong θ (x↓→return (bʰ x) (GA.π∞-Data.b↓ d x)))
        (map-beta θ₀ (b! x))

  σ : ∀ (γ : GA.CT) (a : GA.CT) (b : GA.CT)
    → W.Observable GA.obsStr (GA.σ γ a b)
    → θ (GA.σ γ a b) ≡ GB.σ (θ γ) (θ a) (θ b)
  σ γʰ aʰ bʰ observable =
    θ (GA.σ γʰ aʰ bʰ)
      ≡⟨ cong θ (cong₃ GA.σ γ≡return a≡return b≡return) ⟩
    θ (GA.σ (return γ!) (return a!) (return b!))
      ≡⟨ cong θ (GA.σ≡return γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    θ (return (GA.σ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
      ≡⟨ map-beta θ₀ (GA.σ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    return (θ₀ (GA.σ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
      ≡⟨ cong return (θ-σ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    return (GB.σ₀ (θ₀ γ!) (θ₀ a!) (θ₀ b!)
      (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!)
      (θ-kt̂ b! kb!) (θ-kt̂▷₁ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
      ≡⟨ sym (GB.σ≡return (θ₀ γ!) (θ₀ a!) (θ₀ b!)
        (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!)
        (θ-kt̂ b! kb!) (θ-kt̂▷₁ γ! a! b! kγ! ka! ka₁! kb! kb₁!)) ⟩
    GB.σ (return (θ₀ γ!)) (return (θ₀ a!)) (return (θ₀ b!))
      ≡⟨ cong₃ GB.σ (sym θγ≡return) (sym θa≡return) (sym θb≡return) ⟩
    GB.σ (θ γʰ) (θ aʰ) (θ bʰ) ∎
    where
    open ≡-Reasoning
    kσ = σ-obs γʰ aʰ bʰ observable
    d = GA.σ-view γʰ aʰ bʰ kσ
    kγ = GA.σ-Data.kγ d
    ka = GA.σ-Data.ka d
    ka₁ = GA.σ-Data.ka₁ d
    kb = GA.σ-Data.kb d
    kb₁ = GA.σ-Data.kb₁ d
    γ! : GA.Atom
    γ! = GA.σ-Data.γ! d
    a! : GA.Atom
    a! = GA.σ-Data.a! d
    b! : GA.Atom
    b! = GA.σ-Data.b! d
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.σ-Data.kγ! d
    ka! : GA.[ a! ]₀ ≡ GA.t̂
    ka! = GA.σ-Data.ka! d
    ka₁! : GA.ty₁₀ a! ka! ≡ γ!
    ka₁! = GA.σ-Data.ka₁! d
    kb! : GA.[ b! ]₀ ≡ GA.t̂
    kb! = GA.σ-Data.kb! d
    kδ = GA.▷-Data.k▷ (GA.▷-data γʰ aʰ kγ ka ka₁)
    kb₁! : GA.ty₁₀ b! kb! ≡ GA.▷₀ γ! a! kγ! ka! ka₁!
    kb₁! = GA.σ-Data.kb₁! d
    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.σ-Data.γ↓ d)
    a≡return : aʰ ≡ return a!
    a≡return = x↓→return aʰ (GA.σ-Data.a↓ d)
    b≡return : bʰ ≡ return b!
    b≡return = x↓→return bʰ (GA.σ-Data.b↓ d)
    θγ≡return : θ γʰ ≡ return (θ₀ γ!)
    θγ≡return = trans (cong θ γ≡return) (map-beta θ₀ γ!)
    θa≡return : θ aʰ ≡ return (θ₀ a!)
    θa≡return = trans (cong θ a≡return) (map-beta θ₀ a!)
    θb≡return : θ bʰ ≡ return (θ₀ b!)
    θb≡return = trans (cong θ b≡return) (map-beta θ₀ b!)

G₁ : ∀ {ℓA} {A B : M.Algebra ℓA} → M.Hom A B → W.Hom (G₀ A) (G₀ B)
G₁ f = record
  { θ = G₁.θ f
  ; [_] = G₁.[_] f
  ; k̂ = G₁.k̂ f
  ; ĉ = G₁.ĉ f
  ; t̂ = G₁.t̂ f
  ; ty₁ = G₁.ty₁ f
  ; ∙ = G₁.∙ f
  ; ▷ = G₁.▷ f
  ; u = G₁.u f
  ; π = G₁.π f
  ; π∞ = G₁.π∞ f
  ; σ = G₁.σ f
  }

G : ∀ {ℓA} → Functor (M.Cat ℓA) (W.Cat (lsuc ℓA))
G = record
  { ob = G₀
  ; hom = G₁
  ; id = id
  ; comp = comp
  ; resp = resp
  }
  where
  id-θ₀ : ∀ {ℓA} {A : M.Algebra ℓA} (x : G₀.Atom A) → G₁.θ₀ (M.id {A = A}) x ≡ x
  id-θ₀ (G₀.con _) = ≡.refl
  id-θ₀ (G₀.ty _) = ≡.refl
  id-θ₀ G₀.k̂ = ≡.refl
  id-θ₀ G₀.ĉ = ≡.refl
  id-θ₀ G₀.t̂ = ≡.refl

  id-θ : ∀ {ℓA} {A : M.Algebra ℓA} (x : G₀.CT A)
    → G₁.θ (M.id {A = A}) x ≡ x
  id-θ {A = A} (P ⊢ x) =
    G₀.mkCT≡ A (λ p → p .∧e₂) (λ p → ∧i tt* , p)
      (λ p q → id-θ₀ (x q))

  id : ∀ {ℓA} {A : M.Algebra ℓA} → G₁ (M.id {A = A}) W.≈ W.id {A = G₀ A}
  id = W.mk≈ (λ x _ → id-θ x)

  comp-θ₀ : ∀ {ℓA} {A B C : M.Algebra ℓA} (f : M.Hom A B) (g : M.Hom B C) (x : G₀.Atom A)
    → G₁.θ₀ (g M.∘ f) x ≡ G₁.θ₀ g (G₁.θ₀ f x)
  comp-θ₀ f g (G₀.con _) = ≡.refl
  comp-θ₀ f g (G₀.ty _) = ≡.refl
  comp-θ₀ f g G₀.k̂ = ≡.refl
  comp-θ₀ f g G₀.ĉ = ≡.refl
  comp-θ₀ f g G₀.t̂ = ≡.refl

  comp-θ : ∀ {ℓA} {A B C : M.Algebra ℓA}
    → (f : M.Hom A B) (g : M.Hom B C) (x : G₀.CT A)
    → G₁.θ (g M.∘ f) x ≡ G₁.θ g (G₁.θ f x)
  comp-θ {C = C} f g (P ⊢ x) =
    G₀.mkCT≡ C (λ p → ∧i tt* , p) (λ p → p .∧e₂)
      (λ p q → comp-θ₀ f g (x (p .∧e₂)))

  comp : ∀ {ℓA} {A B C : M.Algebra ℓA} (f : M.Hom A B) (g : M.Hom B C)
    → G₁ (g M.∘ f) W.≈ (G₁ g W.∘ G₁ f)
  comp f g = W.mk≈ (λ x _ → comp-θ f g x)

  resp-θ₀ : ∀ {ℓA} {A B : M.Algebra ℓA} {f g : M.Hom A B} → f M.≈ g → (x : G₀.Atom A)
    → G₁.θ₀ f x ≡ G₁.θ₀ g x
  resp-θ₀ p (G₀.con γ) = ≡.cong G₀.con (p .M.con≡ γ)
  resp-θ₀ p (G₀.ty a) = ≡.cong G₀.ty (p .M.ty≡ a)
  resp-θ₀ p G₀.k̂ = ≡.refl
  resp-θ₀ p G₀.ĉ = ≡.refl
  resp-θ₀ p G₀.t̂ = ≡.refl

  resp-θ : ∀ {ℓA} {A B : M.Algebra ℓA} {f g : M.Hom A B}
    → f M.≈ g → (x : G₀.CT A) → G₁.θ f x ≡ G₁.θ g x
  resp-θ {B = B} p (P ⊢ x) =
    G₀.mkCT≡ B (λ q → q) (λ q → q)
      (λ q r → resp-θ₀ p (x (q .∧e₂)))

  resp : ∀ {ℓA} {A B : M.Algebra ℓA} {f g : M.Hom A B} → f M.≈ g → G₁ f W.≈ G₁ g
  resp p = W.mk≈ (λ x _ → resp-θ p x)
