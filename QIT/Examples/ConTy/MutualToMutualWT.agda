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
  open W.ObservableStr obsStr using (Observable; conᵒ; tyᵒ)

  ty₁ : CT → CT
  ty₁ a* =
    a* >>= λ a →
    assume ([ a ]₀ ≡ t̂) λ ka →
    return (ty₁₀ a ka)

  ty₁≡return : ∀ γ a → MA.ty₁ a ≡ γ
    → ty₁ (return (ty a)) ≡ return (con γ)
  ty₁≡return γ a p = mk≡↓ (∧i tt* , ∧i refl , tt*) tt* (cong con p)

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

  kcon : (γ : MA.Con) → [ return (con γ) ] ≡ cʰ
  kcon γ = mk≡↓ (∧i tt* , tt*) tt* refl

  kty : (a : MA.Ty) → [ return (ty a) ] ≡ tʰ
  kty a = mk≡↓ (∧i tt* , tt*) tt* refl


  ConΣ₀≅Con : ConΣ₀ ≅ˢ MA.Con
  ConΣ₀≅Con = record
    { to = ConΣ₀→Con
    ; from = Con→ConΣ₀
    ; rinv = λ {(con γ , refl) → refl}
    ; linv = λ γ → refl }

  []⁻ : ∀ x* → [ x* ] ↓ → x* ↓
  []⁻ x* [x]↓ = [x]↓ .∧e₂

  Obs→↓ : ∀ {x} → Observable x → x ↓
  Obs→↓ {x} (conᵒ kx) = []⁻ x (transp↓⁻ kx tt*)
  Obs→↓ {x} (tyᵒ kx) = []⁻ x (transp↓⁻ kx tt*)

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

  ty-Ty₀ : (γ : Atom) → (kγ : [ γ ]₀ ≡ t̂) → ty (Ty₀ γ kγ) ≡ γ
  ty-Ty₀ (ty γ) refl = refl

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

  getTy₁-kind : (γ a : CT)
    → (kγ : [ γ ] ≡ cʰ)
    → (ka : [ a ] ≡ tʰ)
    → (ka₁ : ty₁ a ≡ γ)
    → ty₁₀ (getTyAtom a ka) (tyKind a ka) ≡ getConAtom γ kγ
  getTy₁-kind γ a kγ ka ka₁ = transp!⁻ ka₁ (con↓ γ kγ)

  getTyΣ₀ : (aʰ : CT) → (ka : [ aʰ ] ≡ tʰ) → TyΣ₀
  getTyΣ₀ aʰ ka = getTyAtom aʰ ka , tyKind aʰ ka

  getTy : (aʰ : CT) → (ka : [ aʰ ] ≡ tʰ) → MA.Ty
  getTy aʰ ka = TyΣ₀→Ty (getTyΣ₀ aʰ ka)

  ConΣ : Set _
  ConΣ = ΣP CT λ γ → [ γ ] ≡ cʰ
  ConΣ→Con : ConΣ → MA.Con
  ConΣ→Con (γ , kγ) = []≡cʰ→Con γ kγ
  Con→ConΣ : MA.Con → ConΣ
  Con→ConΣ γ = return (con γ) , mk≡↓ (∧i tt* , tt*) tt* refl
  TyΣ : Set _
  TyΣ = ΣP CT λ a → [ a ] ≡ tʰ
  TyΣ→Ty : TyΣ → MA.Ty
  TyΣ→Ty (a , ka) = []≡tʰ→Ty a ka
  Ty→TyΣ : MA.Ty → TyΣ
  Ty→TyΣ a = return (ty a) , mk≡↓ (∧i tt* , tt*) tt* refl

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

  module ∙ where
    ∙₀ : Atom
    ∙₀ = con MA.∙

    k∙₀ : [ ∙₀ ]₀ ≡ ĉ
    k∙₀ = refl

    ∙ : CT
    ∙ = return ∙₀

    record Data : Prop (lsuc ℓA) where
      ∙↓ : ∙ ↓
      ∙↓ = tt*
      ∙! : Atom
      ∙! = ∙ ! ∙↓
      k∙! : [ ∙ ] ! ([]↓ ∙ ∙↓) ≡ ĉ
      k∙! = refl 
      k∙ : [ ∙ ] ≡ cʰ
      k∙ = mk≡↓ ([]↓ ∙ ∙↓) tt* k∙!

      η : ∙ ≡ return ∙₀
      η = refl

    open Data public

    ∙↓→Data : (∙↓ : ∙ ↓) → Data
    ∙↓→Data ∙↓ = record {}

    k∙→Data : (k∙ : [ ∙ ] ≡ cʰ) → Data
    k∙→Data k∙ = ∙↓→Data (con↓ _ k∙)

    dat : Data
    dat = record {}

    Obs→k∙
      : Observable ∙
      → [ ∙ ] ≡ cʰ
    Obs→k∙ obs = k∙ (∙↓→Data (Obs→↓ obs))

  open ∙ using (∙₀; ∙; k∙₀; k∙; ∙↓→Data; k∙→Data; Obs→k∙) public

  module ▷ where
    ▷₀ : (γ a : Atom) → (kγ : [ γ ]₀ ≡ ĉ) → (ka : [ a ]₀ ≡ t̂) → ty₁₀ a ka ≡ γ → Atom
    ▷₀ (con γ) (ty a) kγ ka a₁ = con (MA.▷ γ a (con-inj a₁))

    k▷₀ : (γ a : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → [ ▷₀ γ a kγ ka a₁ ]₀ ≡ ĉ
    k▷₀ (con γ) (ty a) kγ ka a₁ = refl

    η₀ : ∀ γ a
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → Con₀ (▷₀ γ a kγ ka a₁) (k▷₀ γ a kγ ka a₁)
      ≡ MA.▷ (Con₀ γ kγ) (Ty₀ a ka) (Ty₀₁ γ a kγ ka a₁)
    η₀ (con γ) (ty a) kγ ka a₁ = refl

    ▷ : CT → CT → CT
    ▷ γʰ aʰ =
      γʰ >>= λ γ →
      aʰ >>= λ a →
      assume ([ γ ]₀ ≡ ĉ) λ kγ →
      assume ([ a ]₀ ≡ t̂) λ ka →
      assume (ty₁₀ a ka ≡ γ) λ ka₁ →
      return (▷₀ γ a kγ ka ka₁)

    record Data (γ a : CT) : Prop (lsuc ℓA) where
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
      kγ = mk≡↓ ([]↓ γ γ↓) tt* kγ!
      ka : [ a ] ≡ tʰ
      ka = mk≡↓ ([]↓ a a↓) tt* ka!
      ka₁ : ty₁ a ≡ γ
      ka₁ = mk≡↓ (ty₁↓ a ka) γ↓ ka₁!

      ▷↓ : ▷ γ a ↓
      ▷↓ =
        ∧i γ↓ ,
        ∧i a↓ ,
        ∧i kγ! ,
        ∧i ka! ,
        ∧i ka₁! ,
        tt*
      ▷! : Atom
      ▷! = ▷ γ a ! ▷↓
      k▷! : [ ▷ γ a ] ! ([]↓ (▷ γ a) ▷↓) ≡ ĉ
      k▷! = k▷₀ γ! a! kγ! ka! ka₁!
      k▷ : [ ▷ γ a ] ≡ cʰ
      k▷ = mk≡↓ ([]↓ (▷ γ a) ▷↓) tt* k▷!

      γᶜ : MA.Con
      γᶜ = []₀≡ĉ→con kγ! .fst
      γᶜ-β : γ! ≡ con γᶜ
      γᶜ-β = []₀≡ĉ→con kγ! .snd
      aᵗ : MA.Ty
      aᵗ = []₀≡t̂→ty ka! .fst
      aᵗ-β : a! ≡ ty aᵗ
      aᵗ-β = []₀≡t̂→ty ka! .snd
      ▷ᶜ : MA.Con
      ▷ᶜ = []₀≡ĉ→con k▷! .fst
      ▷ᶜ-β : ▷! ≡ con ▷ᶜ
      ▷ᶜ-β = []₀≡ĉ→con k▷! .snd

      η : ▷ (return γ!) (return a!) ≡ return (▷₀ γ! a! kγ! ka! ka₁!)
      η = mk≡↓ (subst↓₂ ▷ (x↓→return γ γ↓) (x↓→return a a↓) ▷↓) tt* refl

    open Data public

    ▷↓→Data : ∀ {γ a} (▷↓ : ▷ γ a ↓) → Data γ a
    ▷↓→Data ▷↓ = record
      { γ↓ = ▷↓ .∧e₁
      ; a↓ = ▷↓ .∧e₂ .∧e₁
      ; kγ! = ▷↓ .∧e₂ .∧e₂ .∧e₁
      ; ka! = ▷↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; ka₁! = ▷↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁ }

    k▷→Data : {γ a : CT} (k▷ : [ ▷ γ a ] ≡ cʰ) → Data γ a
    k▷→Data k▷ = ▷↓→Data (con↓ _ k▷)

    dat : (γ a : CT)
      → (kγ : [ γ ] ≡ cʰ)
      → (ka : [ a ] ≡ tʰ)
      → (ka₁ : ty₁ a ≡ γ)
      → Data γ a
    dat γ a kγ ka ka₁ = record
      { γ↓ = con↓ γ kγ
      ; a↓ = ty↓ a ka
      ; kγ! = conKind γ kγ
      ; ka! = tyKind a ka
      ; ka₁! = transp!⁻ ka₁ (con↓ γ kγ) }

    Obs→k▷ : ∀ {γ a}
      → Observable (▷ γ a)
      → [ ▷ γ a ] ≡ cʰ 
    Obs→k▷ obs = k▷ (▷↓→Data (Obs→↓ obs))

  open ▷ using (▷₀; ▷; k▷₀; k▷; ▷↓→Data; k▷→Data; Obs→k▷) public

  ▷η : ∀ γ a kγ ka ka₁
    → ▷ (return γ) (return a)
    ≡ return (▷₀ γ a kγ ka ka₁)
  ▷η γ a kγ ka ka₁ = mk≡↓
    (∧i tt* , ∧i tt* , ∧i kγ , ∧i ka , ∧i ka₁ , tt*)
    tt* refl

  module u where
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

    record Data (γ : CT) : Prop (lsuc ℓA) where
      field
        γ↓ : γ ↓
      γ! : Atom
      γ! = γ ! γ↓
      field
        kγ! : [ γ! ]₀ ≡ ĉ
      kγ : [ γ ] ≡ cʰ
      kγ = mk≡↓ (∧i tt* , γ↓) tt* kγ!
      u↓ : u γ ↓
      u↓ = ∧i γ↓ , ∧i kγ! , tt*
      u! : Atom
      u! = u γ ! u↓
      ku! : [ u! ]₀ ≡ t̂
      ku! = refl
      ku : [ u γ ] ≡ tʰ
      ku = mk≡↓ (∧i tt* , ∧i γ↓ , ∧i kγ! , tt*) tt* refl
      ku₁! : ty₁₀ (u₀ γ! kγ!) refl ≡ γ!
      ku₁! = u₁₀ γ! kγ!
      ku₁ : ty₁ (u γ) ≡ γ
      ku₁ = mk≡↓ (∧i ∧i γ↓ , (∧i kγ! , tt*) , ∧i refl , tt*) γ↓ ku₁!

      γᶜ : MA.Con
      γᶜ = []₀≡ĉ→con kγ! .fst
      γᶜ-β : γ! ≡ con γᶜ
      γᶜ-β = []₀≡ĉ→con kγ! .snd
      uᶜ : MA.Ty
      uᶜ = []₀≡t̂→ty ku! .fst
      uᶜ-β : u! ≡ ty uᶜ
      uᶜ-β = []₀≡t̂→ty ku! .snd

      η : u (return γ!) ≡ return (u₀ γ! kγ!)
      η = mk≡↓ (∧i tt* , ∧i kγ! , tt*) tt* refl

    open Data public

    u↓→Data : ∀ {γ} → (u↓ : u γ ↓) → Data γ
    u↓→Data u↓ = record
      { γ↓ = u↓ .∧e₁
      ; kγ! = u↓ .∧e₂ .∧e₁
      } 

    ku→Data : ∀ {γ} → (ku : [ u γ ] ≡ tʰ) → Data γ
    ku→Data {γ} ku = u↓→Data (ty↓ _ ku)

    dat : (γ : CT) → (kγ : [ γ ] ≡ cʰ) → Data γ
    dat γ kγ = record
      { γ↓ = con↓ γ kγ
      ; kγ! = conKind γ kγ}

    Obs→ku : ∀ {γ}
      → Observable (u γ)
      → [ u γ ] ≡ tʰ
    Obs→ku obs = ku (u↓→Data (Obs→↓ obs))

  open u using (u₀; u; ku₀; ku; u₁₀; u↓→Data; ku→Data; Obs→ku) public

  module π where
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
                      (▷.η₀ γ a kγ ka a₁)))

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
                         (▷.η₀ γ a kγ ka a₁))))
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

    record Data (γ a b : CT) : Prop (lsuc ℓA) where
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

      kγ : [ γ ] ≡ cʰ
      kγ = mk≡↓ ([]↓ γ γ↓) tt* kγ!
      ka : [ a ] ≡ tʰ
      ka = mk≡↓ ([]↓ a a↓) tt* ka!
      ka₁ : ty₁ a ≡ γ
      ka₁ = mk≡↓ (ty₁↓ a ka) γ↓ ka₁!
      δ : CT
      δ = ▷ γ a
      module δ = ▷.Data (▷.dat γ a kγ ka ka₁)

      δ↓ : δ ↓
      δ↓ = δ.▷↓
      δ! : Atom
      δ! = δ.▷!
      kδ : [ δ ] ≡ cʰ
      kδ = δ.k▷
      kb : [ b ] ≡ tʰ
      kb = mk≡↓ ([]↓ b b↓) tt* kb!
      kb₁ : ty₁ b ≡ ▷ γ a
      kb₁ = mk≡↓
        (ty₁↓ b kb)
        (con↓ (▷ γ a) (k▷ (▷.dat γ a kγ ka ka₁)))
        kb₁!

      π↓ : π γ a b ↓
      π↓ =
        ∧i γ↓ ,
        ∧i a↓ ,
        ∧i b↓ ,
        ∧i kγ! ,
        ∧i ka! ,
        ∧i ka₁! ,
        ∧i kb! ,
        ∧i kb₁! ,
        tt*
      π! : Atom
      π! = π γ a b ! π↓
      kπ! : [ π γ a b ] ! ([]↓ (π γ a b) π↓) ≡ t̂
      kπ! = refl
      kπ : [ π γ a b ] ≡ tʰ
      kπ = mk≡↓ ([]↓ (π γ a b) π↓) tt* kπ!
      kπ₁! : ty₁₀ π! refl ≡ γ!
      kπ₁! = trans (cong con
        (MA.π₁ (Con₀ γ! kγ!) (Ty₀ a! ka!) (Ty₀ b! kb!)
               (Ty₀₁ γ! a! kγ! ka! ka₁!)
                 (trans (Ty₀₁ δ! b! δ.k▷! kb! kb₁!)
                        (▷.η₀ γ! a! kγ! ka! ka₁!))))
        (con-Con₀ γ! kγ!)
      kπ₁ : ty₁ (π γ a b) ≡ γ
      kπ₁ = mk≡↓ (ty₁↓ (π γ a b) kπ) γ↓ kπ₁!

      γᶜ : MA.Con
      γᶜ = []₀≡ĉ→con kγ! .fst
      γᶜ-β : γ! ≡ con γᶜ
      γᶜ-β = []₀≡ĉ→con kγ! .snd
      aᵗ : MA.Ty
      aᵗ = []₀≡t̂→ty ka! .fst
      aᵗ-β : a! ≡ ty aᵗ
      aᵗ-β = []₀≡t̂→ty ka! .snd
      bᵗ : MA.Ty
      bᵗ = []₀≡t̂→ty kb! .fst
      bᵗ-β : b! ≡ ty bᵗ
      bᵗ-β = []₀≡t̂→ty kb! .snd
      πᵗ : MA.Ty
      πᵗ = []₀≡t̂→ty kπ! .fst
      πᵗ-β : π! ≡ ty πᵗ
      πᵗ-β = []₀≡t̂→ty kπ! .snd

      η : π (return γ!) (return a!) (return b!)
        ≡ return (π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!)
      η =
        mk≡↓ (subst↓₃ π (x↓→return γ γ↓) (x↓→return a a↓) (x↓→return b b↓) π↓) tt* refl

    open Data public

    π↓→Data : ∀ {γ a b} (π↓ : π γ a b ↓) → Data γ a b
    π↓→Data π↓ = record
      { γ↓ = π↓ .∧e₁
      ; a↓ = π↓ .∧e₂ .∧e₁
      ; b↓ = π↓ .∧e₂ .∧e₂ .∧e₁
      ; kγ! = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; ka! = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; ka₁! = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kb! = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kb₁! = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      }

    kπ→Data : {γ a b : CT} (kπ : [ π γ a b ] ≡ tʰ) → Data γ a b
    kπ→Data kπ = π↓→Data (ty↓ _ kπ)

    dat : (γ a b : CT)
      → (kγ : [ γ ] ≡ cʰ)
      → (ka : [ a ] ≡ tʰ)
      → (ka₁ : ty₁ a ≡ γ)
      → (kb : [ b ] ≡ tʰ)
      → (kb₁ : ty₁ b ≡ ▷ γ a)
      → Data γ a b
    dat γ a b kγ ka ka₁ kb kb₁ = record
      { γ↓ = con↓ γ kγ
      ; a↓ = ty↓ a ka
      ; b↓ = ty↓ b kb
      ; kγ! = conKind γ kγ
      ; ka! = tyKind a ka
      ; ka₁! = transp!⁻ ka₁ (con↓ γ kγ)
      ; kb! = tyKind b kb
      ; kb₁! = transp!⁻ kb₁ (con↓ δ' (k▷ δ-data)) }
      where
      δ' : CT
      δ' = ▷ γ a
      δ-data : ▷.Data γ a
      δ-data = ▷.dat γ a kγ ka ka₁

    Obs→kπ : ∀ {γ a b}
      → Observable (π γ a b)
      → [ π γ a b ] ≡ tʰ 
    Obs→kπ obs = kπ (π↓→Data (Obs→↓ obs))

  open π using (π₀; π; kπ₀; kπ; π₁₀; π↓→Data; kπ→Data; Obs→kπ) public

  πη : ∀ γ a b kγ ka ka₁ kb kb₁
    → π (return γ) (return a) (return b)
    ≡ return (π₀ γ a b kγ ka ka₁ kb kb₁)
  πη γ a b kγ ka ka₁ kb kb₁ = mk≡↓
    (∧i tt* , ∧i tt* , ∧i tt* ,
     ∧i kγ , ∧i ka , ∧i ka₁ , ∧i kb , ∧i kb₁ , tt*)
    tt* refl


  module π∞ where
    π∞₀ : (γ : Atom) (X : Set) (b : X → Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (kb : ∀ x → [ b x ]₀ ≡ t̂)
      → (b₁ : ∀ x → ty₁₀ (b x) (kb x) ≡ γ)
      → Atom
    π∞₀ γ X b kγ kb b₁ =
      ty (MA.π∞ (Con₀ γ kγ)
                X
                (λ x → Ty₀ (b x) (kb x))
                p)
      where
      p : (x : X) → MA.ty₁ (Ty₀ (b x) (kb x)) ≡ Con₀ γ kγ
      p x = con-inj
        (trans (ty₁₀-Ty₀ (b x) (kb x))
         (trans (b₁ x)
          (sym (con-Con₀ γ kγ))))

    kπ∞₀ : (γ : Atom) (X : Set) (b : X → Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (kb : ∀ x → [ b x ]₀ ≡ t̂)
      → (b₁ : ∀ x → ty₁₀ (b x) (kb x) ≡ γ)
      → [ π∞₀ γ X b kγ kb b₁ ]₀ ≡ t̂
    kπ∞₀ γ X b kγ kb b₁ = refl

    π∞₁₀ : (γ : Atom) (X : Set) (b : X → Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (kb : ∀ x → [ b x ]₀ ≡ t̂)
      → (b₁ : ∀ x → ty₁₀ (b x) (kb x) ≡ γ)
      → ty₁₀ (π∞₀ γ X b kγ kb b₁) (kπ∞₀ γ X b kγ kb b₁) ≡ γ
    π∞₁₀ γ X b kγ kb b₁ =
      trans
        (sym (ty₁₀-Ty₀ (π∞₀ γ X b kγ kb b₁) (kπ∞₀ γ X b kγ kb b₁)))
        (trans (cong con p) (con-Con₀ γ kγ))
      where
      q : (x : X) → MA.ty₁ (Ty₀ (b x) (kb x)) ≡ Con₀ γ kγ
      q x = Ty₀₁ γ (b x) kγ (kb x) (b₁ x)
      p : MA.ty₁ (Ty₀ (π∞₀ γ X b kγ kb b₁) (kπ∞₀ γ X b kγ kb b₁)) ≡ Con₀ γ kγ
      p = MA.π∞₁ (Con₀ γ kγ) X (λ x → Ty₀ (b x) (kb x)) q
    π∞ : CT → (X : Set) → (X → CT) → CT
    π∞ γʰ X bʰ =
      γʰ >>= λ γ →
      merge bʰ >>= λ b →
      assume ([ γ ]₀ ≡ ĉ) λ kγ →
      assume (∀ x → [ b x ]₀ ≡ t̂) λ kb →
      assume (∀ x → ty₁₀ (b x) (kb x) ≡ γ) λ kb₁ →
      return (π∞₀ γ X b kγ kb kb₁)

    kπ∞-base : (γ : CT) (X : Set) (b : X → CT)
      → [ γ ] ≡ cʰ
      → (∀ x → [ b x ] ≡ tʰ)
      → (∀ x → ty₁ (b x) ≡ γ)
      → [ π∞ γ X b ] ≡ tʰ
    record Data (γ : CT) (X : Set) (b : X → CT) : Prop (lsuc ℓA) where
      field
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

      kγ : [ γ ] ≡ cʰ
      kγ = mk≡↓ ([]↓ γ γ↓) tt* kγ!
      kb : ∀ x → [ b x ] ≡ tʰ
      kb x = mk≡↓ ([]↓ (b x) (b↓ x)) tt* (kb! x)
      kb₁ : ∀ x → ty₁ (b x) ≡ γ
      kb₁ x = mk≡↓
        (ty₁↓ (b x) (kb x))
        (con↓ γ kγ)
        (kb₁! x)

      π∞↓ : π∞ γ X b ↓
      π∞↓ =
        ∧i γ↓ ,
        ∧i b↓ ,
        ∧i kγ! ,
        ∧i kb! ,
        ∧i kb₁! ,
        tt*
      π∞! : Atom
      π∞! = π∞ γ X b ! π∞↓
      kπ∞! : [ π∞ γ X b ] ! ([]↓ (π∞ γ X b) π∞↓) ≡ t̂
      kπ∞! = refl
      kπ∞ : [ π∞ γ X b ] ≡ tʰ
      kπ∞ = mk≡↓ ([]↓ (π∞ γ X b) π∞↓) tt* kπ∞!
      π∞₁ : ty₁ (π∞ γ X b) ≡ γ
      π∞₁ = mk≡↓ l↓ r↓ val≡
        where
        l↓ : ty₁ (π∞ γ X b) ↓
        l↓ = ∧i ty↓ (π∞ γ X b) kπ∞ , ∧i refl , tt*
        r↓ : γ ↓
        r↓ = γ↓
        val≡ : ty₁ (π∞ γ X b) ! l↓ ≡ γ ! r↓
        val≡ = π∞₁₀ γ! X b! kγ! kb! kb₁!

      γᶜ : MA.Con
      γᶜ = []₀≡ĉ→con kγ! .fst
      γᶜ-β : γ! ≡ con γᶜ
      γᶜ-β = []₀≡ĉ→con kγ! .snd
      bᵗ : X → MA.Ty
      bᵗ x = []₀≡t̂→ty (kb! x) .fst
      bᵗ-β : ∀ x → b! x ≡ ty (bᵗ x)
      bᵗ-β x = []₀≡t̂→ty (kb! x) .snd
      π∞ᵗ : MA.Ty
      π∞ᵗ = []₀≡t̂→ty kπ∞! .fst
      π∞ᵗ-β : π∞! ≡ ty π∞ᵗ
      π∞ᵗ-β = []₀≡t̂→ty kπ∞! .snd

      η : π∞ (return γ!) X (λ x → return (b! x))
        ≡ return (π∞₀ γ! X b! kγ! kb! kb₁!)
      η =
        mk≡↓ l↓ tt* refl
        where
        l↓ : π∞ (return γ!) X (λ x → return (b! x)) ↓
        l↓ = ∧i tt* , ∧i (λ _ → tt*) , ∧i kγ! , ∧i kb! , ∧i kb₁! , tt*

    open Data public

    π∞↓→Data : {γ : CT} {X : Set} {b : X → CT}
      → (π∞↓ : π∞ γ X b ↓) → Data γ X b
    π∞↓→Data π∞↓ = record
      { γ↓ = π∞↓ .∧e₁
      ; b↓ = π∞↓ .∧e₂ .∧e₁
      ; kγ! = π∞↓ .∧e₂ .∧e₂ .∧e₁
      ; kb! = π∞↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kb₁! = π∞↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      }

    kπ∞→Data : {γ : CT} {X : Set} {b : X → CT}
       → (kπ∞ : [ π∞ γ X b ] ≡ tʰ) → Data γ X b
    kπ∞→Data kπ∞ = π∞↓→Data (ty↓ _ kπ∞)

    dat : (γ : CT) (X : Set) (b : X → CT)
      → (kγ : [ γ ] ≡ cʰ)
      → (kb : ∀ x → [ b x ] ≡ tʰ)
      → (kb₁ : ∀ x → ty₁ (b x) ≡ γ)
      → Data γ X b
    dat γ X b kγ kb kb₁ = record
      { γ↓ = con↓ γ kγ
      ; b↓ = λ x → ty↓ (b x) (kb x)
      ; kγ! = conKind γ kγ
      ; kb! = λ x → tyKind (b x) (kb x)
       ; kb₁! = λ x → transp!⁻ (kb₁ x) (con↓ γ kγ) }

    kπ∞-base γ X b kγ kb kb₁ =
      Data.kπ∞ (dat γ X b kγ kb kb₁)

    Obs→kπ∞ : ∀ {γ a b}
      → Observable (π∞ γ a b)
      → [ π∞ γ a b ] ≡ tʰ 
    Obs→kπ∞ obs = kπ∞ (π∞↓→Data (Obs→↓ obs))

  open π∞ using (π∞₀; π∞; kπ∞₀; kπ∞; π∞₁₀; π∞↓→Data; kπ∞→Data; Obs→kπ∞) public

  π∞η : ∀ γ X b kγ kb kb₁
    → π∞ (return γ) X (λ x → return (b x))
    ≡ return (π∞₀ γ X b kγ kb kb₁)
  π∞η γ X b kγ kb kb₁ = mk≡↓
    (∧i tt* , (∧i (λ _ → tt*) , ∧i kγ , ∧i kb , ∧i kb₁ , tt*))
    tt* refl
  kπ∞-proof : (γ : CT) (X : Set) (b : X → CT)
    → [ γ ] ≡ cʰ
    → (∀ x → [ b x ] ≡ tʰ)
    → (∀ x → ty₁ (b x) ≡ γ)
    → [ π∞ γ X b ] ≡ tʰ
  kπ∞-proof = π∞.kπ∞-base

  module σ where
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
                      (▷.η₀ γ a kγ ka a₁)))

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
                         (▷.η₀ γ a kγ ka a₁))))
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

    record Data (γ a b : CT) : Prop (lsuc ℓA) where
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

      kγ : [ γ ] ≡ cʰ
      kγ = mk≡↓ ([]↓ γ γ↓) tt* kγ!
      ka : [ a ] ≡ tʰ
      ka = mk≡↓ ([]↓ a a↓) tt* ka!
      ka₁ : ty₁ a ≡ γ
      ka₁ = mk≡↓ (ty₁↓ a ka) γ↓ ka₁!
      δ : CT
      δ = ▷ γ a
      module δ = ▷.Data (▷.dat γ a kγ ka ka₁)

      δ↓ : δ ↓
      δ↓ = δ.▷↓
      δ! : Atom
      δ! = δ.▷!
      kδ : [ δ ] ≡ cʰ
      kδ = δ.k▷
      kb : [ b ] ≡ tʰ
      kb = mk≡↓ ([]↓ b b↓) tt* kb!
      kb₁ : ty₁ b ≡ ▷ γ a
      kb₁ = mk≡↓
        (ty₁↓ b kb)
        (con↓ (▷ γ a) (k▷ (▷.dat γ a kγ ka ka₁)))
        kb₁!

      σ↓ : σ γ a b ↓
      σ↓ =
        ∧i γ↓ ,
        ∧i a↓ ,
        ∧i b↓ ,
        ∧i kγ! ,
        ∧i ka! ,
        ∧i ka₁! ,
        ∧i kb! ,
        ∧i kb₁! ,
        tt*
      σ! : Atom
      σ! = σ γ a b ! σ↓
      kσ! : [ σ γ a b ] ! ([]↓ (σ γ a b) σ↓) ≡ t̂
      kσ! = refl
      kσ : [ σ γ a b ] ≡ tʰ
      kσ = mk≡↓ ([]↓ (σ γ a b) σ↓) tt* kσ!
      kσ₁! : ty₁₀ σ! refl ≡ γ!
      kσ₁! = trans (cong con
        (MA.σ₁ (Con₀ γ! kγ!) (Ty₀ a! ka!) (Ty₀ b! kb!)
               (Ty₀₁ γ! a! kγ! ka! ka₁!)
                 (trans (Ty₀₁ δ! b! δ.k▷! kb! kb₁!)
                        (▷.η₀ γ! a! kγ! ka! ka₁!))))
        (con-Con₀ γ! kγ!)
      kσ₁ : ty₁ (σ γ a b) ≡ γ
      kσ₁ = mk≡↓ (ty₁↓ (σ γ a b) kσ) γ↓ kσ₁!

      γᶜ : MA.Con
      γᶜ = []₀≡ĉ→con kγ! .fst
      γᶜ-β : γ! ≡ con γᶜ
      γᶜ-β = []₀≡ĉ→con kγ! .snd
      aᵗ : MA.Ty
      aᵗ = []₀≡t̂→ty ka! .fst
      aᵗ-β : a! ≡ ty aᵗ
      aᵗ-β = []₀≡t̂→ty ka! .snd
      bᵗ : MA.Ty
      bᵗ = []₀≡t̂→ty kb! .fst
      bᵗ-β : b! ≡ ty bᵗ
      bᵗ-β = []₀≡t̂→ty kb! .snd
      σᵗ : MA.Ty
      σᵗ = []₀≡t̂→ty kσ! .fst
      σᵗ-β : σ! ≡ ty σᵗ
      σᵗ-β = []₀≡t̂→ty kσ! .snd

      η : σ (return γ!) (return a!) (return b!)
        ≡ return (σ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!)
      η =
        mk≡↓ (subst↓₃ σ (x↓→return γ γ↓) (x↓→return a a↓) (x↓→return b b↓) σ↓) tt* refl

    open Data public

    σ↓→Data : ∀ {γ a b} (σ↓ : σ γ a b ↓) → Data γ a b
    σ↓→Data σ↓ = record
      { γ↓ = σ↓ .∧e₁
      ; a↓ = σ↓ .∧e₂ .∧e₁
      ; b↓ = σ↓ .∧e₂ .∧e₂ .∧e₁
      ; kγ! = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; ka! = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; ka₁! = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kb! = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      ; kb₁! = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁
      }

    kσ→Data : {γ a b : CT} (kσ : [ σ γ a b ] ≡ tʰ) → Data γ a b
    kσ→Data kσ = σ↓→Data (ty↓ _ kσ)

    dat : (γ a b : CT)
      → (kγ : [ γ ] ≡ cʰ)
      → (ka : [ a ] ≡ tʰ)
      → (ka₁ : ty₁ a ≡ γ)
      → (kb : [ b ] ≡ tʰ)
      → (kb₁ : ty₁ b ≡ ▷ γ a)
      → Data γ a b
    dat γ a b kγ ka ka₁ kb kb₁ = record
      { γ↓ = con↓ γ kγ
      ; a↓ = ty↓ a ka
      ; b↓ = ty↓ b kb
      ; kγ! = conKind γ kγ
      ; ka! = tyKind a ka
      ; ka₁! = transp!⁻ ka₁ (con↓ γ kγ)
      ; kb! = tyKind b kb
      ; kb₁! = transp!⁻ kb₁ (con↓ δ' (k▷ δ-data')) }
      where
      δ' : CT
      δ' = ▷ γ a
      δ-data' : ▷.Data γ a
      δ-data' = ▷.dat γ a kγ ka ka₁

    Obs→kσ : ∀ {γ a b}
      → Observable (σ γ a b)
      → [ σ γ a b ] ≡ tʰ 
    Obs→kσ obs = kσ (σ↓→Data (Obs→↓ obs))

  open σ using (σ₀; σ; kσ₀; kσ; σ₁₀; σ↓→Data; kσ→Data; Obs→kσ) public

  ση : ∀ γ a b kγ ka ka₁ kb kb₁
    → σ (return γ) (return a) (return b)
    ≡ return (σ₀ γ a b kγ ka ka₁ kb kb₁)
  ση γ a b kγ ka ka₁ kb kb₁ = mk≡↓
    (∧i tt* , ∧i tt* , ∧i tt* ,
     ∧i kγ , ∧i ka , ∧i ka₁ , ∧i kb , ∧i kb₁ , tt*)
    tt* refl


  -- Equations
  module _ where
    σ▷₀ : (γ a b : Atom)
      → (kγ : [ γ ]₀ ≡ ĉ)
      → (ka : [ a ]₀ ≡ t̂)
      → (a₁ : ty₁₀ a ka ≡ γ)
      → (kb : [ b ]₀ ≡ t̂)
      → (b₁ : ty₁₀ b kb ≡ ▷₀ γ a kγ ka a₁)
      → ▷₀ (▷₀ γ a kγ ka a₁) b
           (k▷₀ γ a kγ ka a₁) kb b₁
      ≡ ▷₀ γ (σ₀ γ a b kγ ka a₁ kb b₁)
           kγ (kσ₀ γ a b kγ ka a₁ kb b₁)
           (σ₁₀ γ a b kγ ka a₁ kb b₁)
    σ▷₀ (con γ) (ty a) (ty b) kγ ka a₁ kb b₁ =
      cong con (MA.σ▷ γ a b (con-inj a₁) (con-inj b₁))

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
      cong ty (MA.σπ γ a b d (con-inj a₁) (con-inj b₁) (con-inj d₁))
  

  σ▷ : (γ a b : CT)
    → [ γ ] ≡ cʰ
    → [ a ] ≡ tʰ
    → ty₁ a ≡ γ
    → [ b ] ≡ tʰ
    → ty₁ b ≡ ▷ γ a
    → ▷ (▷ γ a) b ≡ ▷ γ (σ γ a b)
  σ▷ γ a b kγ ka ka₁ kb kb₁ = mk≡↓ pq qq val≡
    where
    s = σ.dat γ a b kγ ka ka₁ kb kb₁
    kδ = ▷.k▷ (▷.dat γ a kγ ka ka₁)
    qq : ▷ γ (σ γ a b) ↓
    qq = ∧i con↓ γ kγ ,
         ∧i ty↓ (σ γ a b) (σ.kσ s) ,
         ∧i conKind γ kγ ,
         ∧i tyKind (σ γ a b) (σ.kσ s) ,
         ∧i getTy₁-kind γ (σ γ a b) kγ (σ.kσ s) (σ.kσ₁ s) ,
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
    s : σ.Data γ a b
    s = σ.dat γ a b kγ ka ka₁ kb kb₁
    kδ : [ ▷ γ a ] ≡ cʰ
    kδ = ▷.k▷ (▷.dat γ a kγ ka ka₁)
    kε : [ ▷ (▷ γ a) b ] ≡ cʰ
    kε = ▷.k▷ (▷.dat (▷ γ a) b kδ kb kb₁)
    kπ' : [ π (▷ γ a) b d ] ≡ tʰ
    kπ' = π.kπ (π.dat (▷ γ a) b d kδ kb kb₁ kd kd₁)
    π₁' : ty₁ (π (▷ γ a) b d) ≡ ▷ γ a
    π₁' = π.kπ₁ (π.kπ→Data kπ')
    k▷s : [ ▷ γ (σ γ a b) ] ≡ cʰ
    k▷s = ▷.k▷
      (▷.dat γ (σ γ a b) kγ (σ.kσ s) (σ.kσ₁ s))
    qq : π γ (σ γ a b) d ↓
    qq = ∧i con↓ γ kγ ,
         ∧i ty↓ (σ γ a b) (σ.kσ s) ,
         ∧i ty↓ d kd ,
         ∧i conKind γ kγ ,
         ∧i tyKind (σ γ a b) (σ.kσ s) ,
         ∧i getTy₁-kind γ (σ γ a b) kγ (σ.kσ s) (σ.kσ₁ s) ,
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
     ; k∙ = ∙.k∙ ∙.dat
    ; ▷ = ▷
     ; k▷ = λ γ a kγ ka ka₁ → ▷.k▷ (▷.dat γ a kγ ka ka₁)
     ; ▷-γ = λ γ a k▷ → ▷.kγ (▷.k▷→Data k▷)
     ; ▷-a = λ γ a k▷ → ▷.ka (▷.k▷→Data k▷)
     ; ▷-a₁ = λ γ a k▷ → ▷.ka₁ (▷.k▷→Data k▷)
    ; u = u
     ; ku = λ γ kγ → u.ku (u.dat γ kγ)
     ; u₁ = λ γ kγ → u.ku₁ (u.dat γ kγ)
     ; u-γ = λ γ ku' → u.kγ (u.ku→Data ku')
    ; π = π
    ; kπ = λ γ a b kγ ka ka₁ kb kb₁ →
          π.kπ (π.dat γ a b kγ ka ka₁ kb kb₁)
     ; π₁ = λ γ a b kπ → π.kπ₁ (π.kπ→Data kπ)
     ; π-γ = λ γ a b kπ → π.kγ (π.kπ→Data kπ)
     ; π-a = λ γ a b kπ → π.ka (π.kπ→Data kπ)
     ; π-a₁ = λ γ a b kπ → π.ka₁ (π.kπ→Data kπ)
     ; π-b = λ γ a b kπ → π.kb (π.kπ→Data kπ)
     ; π-b₁ = λ γ a b kπ → π.kb₁ (π.kπ→Data kπ)
    ; π∞ = π∞
    ; kπ∞ = λ γ X b kγ kb b₁ →
           π∞.Data.kπ∞ (π∞.kπ∞→Data (kπ∞-proof γ X b kγ kb b₁))
      ; π∞₁ = λ γ X b kπ∞ → π∞.Data.π∞₁ (π∞.kπ∞→Data kπ∞)
      ; π∞-γ = λ γ X b kπ∞ → π∞.Data.kγ (π∞.kπ∞→Data kπ∞)
      ; π∞-b = λ γ X b kπ∞ → π∞.Data.kb (π∞.kπ∞→Data kπ∞)
      ; π∞-b₁ = λ γ X b kπ∞ → π∞.Data.kb₁ (π∞.kπ∞→Data kπ∞)
    ; σ = σ
    ; kσ = λ γ a b kγ ka ka₁ kb kb₁ →
         σ.kσ (σ.dat γ a b kγ ka ka₁ kb kb₁)
     ; σ₁ = λ γ a b kσ → σ.kσ₁ (σ.kσ→Data kσ)
     ; σ-γ = λ γ a b kσ → σ.kγ (σ.kσ→Data kσ)
     ; σ-a = λ γ a b kσ → σ.ka (σ.kσ→Data kσ)
     ; σ-a₁ = λ γ a b kσ → σ.ka₁ (σ.kσ→Data kσ)
     ; σ-b = λ γ a b kσ → σ.kb (σ.kσ→Data kσ)
     ; σ-b₁ = λ γ a b kσ → σ.kb₁ (σ.kσ→Data kσ)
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
  module WGA = W.Algebra (G₀ A)
  module WGB = W.Algebra (G₀ B)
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

  θ↓ : ∀ x → x ↓ → θ x ↓
  θ↓ x x↓ = ∧i tt* , x↓
  θ↓⁻ : ∀ x → θ x ↓ → x ↓
  θ↓⁻ x θx↓ = θx↓ .∧e₂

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

  ∙ : θ GA.∙.∙ ≡ GB.∙.∙
  ∙ = mk≡↓ (∧i tt* , tt*) tt* (≡.cong GB.con f.∙ᴿ)

  ▷-obs : (γ a : GA.CT) → WGA.Observable (GA.▷ γ a)
    → GA.[ GA.▷ γ a ] ≡ GA.cʰ
  ▷-obs γ a (W.conᵒ k) = k
  ▷-obs γ a (W.tyᵒ k) = GA.▷.Obs→k▷ (W.tyᵒ k)

  u-obs : (γ : GA.CT) → WGA.Observable (GA.u γ)
    → GA.[ GA.u γ ] ≡ GA.tʰ
  u-obs γ (W.conᵒ k) = GA.u.Obs→ku (W.conᵒ k)
  u-obs γ (W.tyᵒ k) = k

  π-obs : (γ a b : GA.CT) → WGA.Observable (GA.π γ a b)
    → GA.[ GA.π γ a b ] ≡ GA.tʰ
  π-obs γ a b (W.conᵒ k) = GA.π.Obs→kπ (W.conᵒ k)
  π-obs γ a b (W.tyᵒ k) = k

  σ-obs : (γ a b : GA.CT) → WGA.Observable (GA.σ γ a b)
    → GA.[ GA.σ γ a b ] ≡ GA.tʰ
  σ-obs γ a b (W.conᵒ k) = GA.σ.Obs→kσ (W.conᵒ k)
  σ-obs γ a b (W.tyᵒ k) = k

  π∞-obs : (γ : GA.CT) (X : Set) (b : X → GA.CT)
    → WGA.Observable (GA.π∞ γ X b)
    → GA.[ GA.π∞ γ X b ] ≡ GA.tʰ
  π∞-obs γ X b (W.conᵒ k) = GA.π∞.Obs→kπ∞ (W.conᵒ k)
  π∞-obs γ X b (W.tyᵒ k) = k

  ▷ : ∀ (γ : GA.CT) (a : GA.CT)
    → WGA.Observable (GA.▷ γ a)
    → θ (GA.▷ γ a) ≡ GB.▷ (θ γ) (θ a)
  ▷ γʰ aʰ obs =
    θ (GA.▷ γʰ aʰ)
      ≡⟨ cong θ (cong₂ GA.▷ γ≡return a≡return) ⟩
    θ (GA.▷ (return γ!) (return a!))
       ≡⟨ cong θ (GA.▷η γ! a! kγ! ka! ka₁!) ⟩
    θ (return (GA.▷₀ γ! a! kγ! ka! ka₁!))
      ≡⟨ map-beta θ₀ (GA.▷₀ γ! a! kγ! ka! ka₁!) ⟩
    return (θ₀ (GA.▷₀ γ! a! kγ! ka! ka₁!))
      ≡⟨ cong return (θ-▷₀ γ! a! kγ! ka! ka₁!) ⟩
    return (GB.▷₀ (θ₀ γ!) (θ₀ a!)
      (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!))
       ≡⟨ sym (GB.▷η (θ₀ γ!) (θ₀ a!)
          (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!)
          (θ-kt̂₁ γ! a! kγ! ka! ka₁!)) ⟩
    GB.▷ (return (θ₀ γ!)) (return (θ₀ a!))
      ≡⟨ cong₂ GB.▷ (sym θγ≡return) (sym θa≡return) ⟩
    GB.▷ (θ γʰ) (θ aʰ) ∎
    where
    open ≡-Reasoning
    k▷ = ▷-obs γʰ aʰ obs
    d = GA.▷.k▷→Data k▷
    open GA.▷.Data d

    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.▷.γ↓ d)
    a≡return : aʰ ≡ return a!
    a≡return = x↓→return aʰ (GA.▷.a↓ d)
    θγ≡return : θ γʰ ≡ return (θ₀ γ!)
    θγ≡return = trans (cong θ γ≡return) (map-beta θ₀ γ!)
    θa≡return : θ aʰ ≡ return (θ₀ a!)
    θa≡return = trans (cong θ a≡return) (map-beta θ₀ a!)

  u : ∀ (γ : GA.CT)
    → WGA.Observable (GA.u γ)
    → θ (GA.u γ) ≡ GB.u (θ γ)
  u γʰ obs =
    θ (GA.u γʰ)
      ≡⟨ cong (λ γ → θ (GA.u γ)) γ≡return ⟩
    θ (GA.u (return γ!))
       ≡⟨ cong θ duγ.η ⟩
    θ (return (GA.u₀ γ! kγ!))
      ≡⟨ map-beta θ₀ (GA.u₀ γ! kγ!) ⟩
    return (θ₀ (GA.u₀ γ! kγ!))
      ≡⟨ cong return (θ-u₀ γ! kγ!) ⟩
    return (GB.u₀ (θ₀ γ!) (θ-kĉ γ! kγ!))
       ≡⟨ sym (GB.u.η duθγ) ⟩
    GB.u (return (θ₀ γ!))
      ≡⟨ cong GB.u (sym θγ≡return) ⟩
    GB.u (θ γʰ) ∎
    where
    open ≡-Reasoning
    ku = u-obs γʰ obs
    duγ : GA.u.Data γʰ
    duγ = GA.u.ku→Data ku
    module duγ = GA.u.Data duγ 
    duθγ : GB.u.Data (θ γʰ)
    duθγ = GB.u.dat (θ γʰ) (mk≡↓ (GB.[]↓ (θ γʰ) (θ↓ γʰ duγ.γ↓)) tt* (θ-kĉ duγ.γ! duγ.kγ!))
    module duθγ = GB.u.Data duθγ 
    γ! : GA.Atom
    γ! = GA.u.γ! duγ
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.u.kγ! duγ
    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.u.γ↓ duγ)
    θγ≡return : θ γʰ ≡ return (θ₀ γ!)
    θγ≡return = trans (cong θ γ≡return) (map-beta θ₀ γ!)

  π : ∀ (γ : GA.CT) (a : GA.CT) (b : GA.CT)
    → WGA.Observable (GA.π γ a b)
    → θ (GA.π γ a b) ≡ GB.π (θ γ) (θ a) (θ b)
  π γʰ aʰ bʰ obs =
    θ (GA.π γʰ aʰ bʰ)
      ≡⟨ cong θ (cong₃ GA.π γ≡return a≡return b≡return) ⟩
    θ (GA.π (return γ!) (return a!) (return b!))
       ≡⟨ cong θ (GA.πη γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    θ (return (GA.π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
      ≡⟨ map-beta θ₀ (GA.π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    return (θ₀ (GA.π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
      ≡⟨ cong return (θ-π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    return (GB.π₀ (θ₀ γ!) (θ₀ a!) (θ₀ b!)
      (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!)
      (θ-kt̂ b! kb!) (θ-kt̂▷₁ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
       ≡⟨ sym (GB.πη (θ₀ γ!) (θ₀ a!) (θ₀ b!)
        (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!)
         (θ-kt̂ b! kb!) (θ-kt̂▷₁ γ! a! b! kγ! ka! ka₁! kb! kb₁!)) ⟩
    GB.π (return (θ₀ γ!)) (return (θ₀ a!)) (return (θ₀ b!))
      ≡⟨ cong₃ GB.π (sym θγ≡return) (sym θa≡return) (sym θb≡return) ⟩
    GB.π (θ γʰ) (θ aʰ) (θ bʰ) ∎
    where
    open ≡-Reasoning
    kπ = π-obs γʰ aʰ bʰ obs
    d = GA.π.kπ→Data kπ
    open GA.π.Data d

    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.π.γ↓ d)
    a≡return : aʰ ≡ return a!
    a≡return = x↓→return aʰ (GA.π.a↓ d)
    b≡return : bʰ ≡ return b!
    b≡return = x↓→return bʰ (GA.π.b↓ d)
    θγ≡return : θ γʰ ≡ return (θ₀ γ!)
    θγ≡return = trans (cong θ γ≡return) (map-beta θ₀ γ!)
    θa≡return : θ aʰ ≡ return (θ₀ a!)
    θa≡return = trans (cong θ a≡return) (map-beta θ₀ a!)
    θb≡return : θ bʰ ≡ return (θ₀ b!)
    θb≡return = trans (cong θ b≡return) (map-beta θ₀ b!)

  π∞ : ∀ (γ : GA.CT) (X : Set) (b : X → GA.CT)
    → WGA.Observable (GA.π∞ γ X b)
    → θ (GA.π∞ γ X b) ≡ GB.π∞ (θ γ) X (λ x → θ (b x))
  π∞ γʰ X bʰ obs =
    θ (GA.π∞ γʰ X bʰ)
      ≡⟨ cong (λ γ → θ (GA.π∞ γ X bʰ)) γ≡return ⟩
    θ (GA.π∞ (return γ!) X bʰ)
      ≡⟨ cong (θ ∘ GA.π∞ (return γ!) X) b≡return ⟩
    θ (GA.π∞ (return γ!) X (λ x → return (b! x)))
       ≡⟨ cong θ (GA.π∞η γ! X b! kγ! kb! kb₁!) ⟩
     θ (return (GA.π∞₀ γ! X b! kγ! kb! kb₁!))
       ≡⟨ map-beta θ₀ (GA.π∞₀ γ! X b! kγ! kb! kb₁!) ⟩
     return (θ₀ (GA.π∞₀ γ! X b! kγ! kb! kb₁!))
      ≡⟨ cong return (θ-π∞₀ γ! X b! kγ! kb! kb₁!) ⟩
    return (GB.π∞₀ (θ₀ γ!) X (λ x → θ₀ (b! x))
      (θ-kĉ γ! kγ!) (λ x → θ-kt̂ (b! x) (kb! x))
      (λ x → θ-kt̂₁ γ! (b! x) kγ! (kb! x) (kb₁! x)))
       ≡⟨ sym ηB ⟩
    GB.π∞ (return (θ₀ γ!)) X (λ x → return (θ₀ (b! x)))
      ≡⟨ cong (GB.π∞ (return (θ₀ γ!)) X) (sym θb≡return) ⟩
    GB.π∞ (return (θ₀ γ!)) X (λ x → θ (bʰ x))
      ≡⟨ cong (λ γ → GB.π∞ γ X (λ x → θ (bʰ x))) (sym θγ≡return) ⟩
    GB.π∞ (θ γʰ) X (λ x → θ (bʰ x)) ∎
    where
    open ≡-Reasoning
    kπ∞ = π∞-obs γʰ X bʰ obs
    d = GA.π∞.kπ∞→Data kπ∞
    open GA.π∞.Data d

    ηB = GB.π∞η (θ₀ γ!) X (λ x → θ₀ (b! x))
      (θ-kĉ γ! kγ!) (λ x → θ-kt̂ (b! x) (kb! x))
      (λ x → θ-kt̂₁ γ! (b! x) kγ! (kb! x) (kb₁! x))
    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.π∞.γ↓ d)
    b≡return : bʰ ≡ (λ x → return (b! x))
    b≡return = funExt λ x → x↓→return (bʰ x) (GA.π∞.b↓ d x)
    θγ≡return : θ γʰ ≡ return (θ₀ γ!)
    θγ≡return = trans (cong θ γ≡return) (map-beta θ₀ γ!)
    θb≡return : (λ x → θ (bʰ x)) ≡ (λ x → return (θ₀ (b! x)))
    θb≡return = funExt λ x →
      trans (cong θ (x↓→return (bʰ x) (GA.π∞.b↓ d x)))
        (map-beta θ₀ (b! x))

  σ : ∀ (γ : GA.CT) (a : GA.CT) (b : GA.CT)
    → WGA.Observable (GA.σ γ a b)
    → θ (GA.σ γ a b) ≡ GB.σ (θ γ) (θ a) (θ b)
  σ γʰ aʰ bʰ obs =
    θ (GA.σ γʰ aʰ bʰ)
      ≡⟨ cong θ (cong₃ GA.σ γ≡return a≡return b≡return) ⟩
    θ (GA.σ (return γ!) (return a!) (return b!))
       ≡⟨ cong θ (GA.ση γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    θ (return (GA.σ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
      ≡⟨ map-beta θ₀ (GA.σ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    return (θ₀ (GA.σ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
      ≡⟨ cong return (θ-σ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!) ⟩
    return (GB.σ₀ (θ₀ γ!) (θ₀ a!) (θ₀ b!)
      (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!)
      (θ-kt̂ b! kb!) (θ-kt̂▷₁ γ! a! b! kγ! ka! ka₁! kb! kb₁!))
       ≡⟨ sym ηS ⟩
    GB.σ (return (θ₀ γ!)) (return (θ₀ a!)) (return (θ₀ b!))
      ≡⟨ cong₃ GB.σ (sym θγ≡return) (sym θa≡return) (sym θb≡return) ⟩
    GB.σ (θ γʰ) (θ aʰ) (θ bʰ) ∎
    where
    open ≡-Reasoning
    kσ = σ-obs γʰ aʰ bʰ obs
    d = GA.σ.kσ→Data kσ
    open GA.σ.Data d

    ηS = GB.ση (θ₀ γ!) (θ₀ a!) (θ₀ b!)
      (θ-kĉ γ! kγ!) (θ-kt̂ a! ka!) (θ-kt̂₁ γ! a! kγ! ka! ka₁!)
      (θ-kt̂ b! kb!) (θ-kt̂▷₁ γ! a! b! kγ! ka! ka₁! kb! kb₁!)
    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.σ.γ↓ d)
    a≡return : aʰ ≡ return a!
    a≡return = x↓→return aʰ (GA.σ.a↓ d)
    b≡return : bʰ ≡ return b!
    b≡return = x↓→return bʰ (GA.σ.b↓ d)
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
