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

  [[x]]₀≡k̂ : ∀ x → [ [ x ]₀ ]₀ ≡ k̂
  [[x]]₀≡k̂ (con γ) = refl
  [[x]]₀≡k̂ (ty a) = refl
  [[x]]₀≡k̂ k̂ = refl
  [[x]]₀≡k̂ ĉ = refl
  [[x]]₀≡k̂ t̂ = refl

  [k̂]₀≡k̂ : [ k̂ ]₀ ≡ k̂
  [k̂]₀≡k̂ = refl

  [_] : CT → CT
  [_] = map [_]₀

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

  ConΣ = ΣP Atom λ γ → [ γ ]₀ ≡ ĉ
  ConΣ→Con : ConΣ → MA.Con
  ConΣ→Con (con γ , kγ) = γ
  Con→ConΣ : MA.Con → ConΣ
  Con→ConΣ γ = (con γ , refl)
  TyΣ : Set ℓA
  TyΣ = ΣP Atom λ a → [ a ]₀ ≡ t̂
  TyΣ→Ty : TyΣ → MA.Ty
  TyΣ→Ty (ty a , ka) = a
  Ty→TyΣ : MA.Ty → TyΣ
  Ty→TyΣ a = ty a , refl

  ConΣ≅Con : ConΣ ≅ˢ MA.Con
  ConΣ≅Con = record
    { to = ConΣ→Con
    ; from = Con→ConΣ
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
  Con₀ γ kγ = ConΣ→Con (γ , kγ)

  con-Con₀ : (γ : Atom) → (kγ : [ γ ]₀ ≡ ĉ) → con (Con₀ γ kγ) ≡ γ
  con-Con₀ (con γ) refl = refl

  Ty₀ : (a : Atom) → [ a ]₀ ≡ t̂ → MA.Ty
  Ty₀ a ka = TyΣ→Ty (a , ka)

  ∙₀ : Atom
  ∙₀ = con MA.∙

  ▷₀ : (γ a : Atom) → (kγ : [ γ ]₀ ≡ ĉ) → (ka : [ a ]₀ ≡ t̂) → ty₁₀ a ka ≡ γ → Atom
  ▷₀ (con γ) (ty a) kγ ka a₁ = con (MA.▷ γ a (con-inj a₁))

  k▷₀ : (γ a : Atom)
    → (kγ : [ γ ]₀ ≡ ĉ)
    → (ka : [ a ]₀ ≡ t̂)
    → (a₁ : ty₁₀ a ka ≡ γ)
    → [ ▷₀ γ a kγ ka a₁ ]₀ ≡ ĉ
  k▷₀ (con γ) (ty a) kγ ka a₁ = refl

  ▷Σ : (γ : ConΣ) → (a : TyΣ) → ty₁₀ (a .fst) (a .snd) ≡ γ .fst → ConΣ
  ▷Σ (γ , kγ) (a , ka) a₁ = ▷₀ γ a kγ ka a₁ , k▷₀ γ a kγ ka a₁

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

  Con₀-▷₀ : (γ a : Atom)
    → (kγ : [ γ ]₀ ≡ ĉ)
    → (ka : [ a ]₀ ≡ t̂)
    → (a₁ : ty₁₀ a ka ≡ γ)
    → Con₀ (▷₀ γ a kγ ka a₁) (k▷₀ γ a kγ ka a₁)
      ≡ MA.▷ (Con₀ γ kγ) (Ty₀ a ka) (Ty₀₁ γ a kγ ka a₁)
  Con₀-▷₀ (con γ) (ty a) kγ ka a₁ = refl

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

  con↓ : (γʰ : CT) → [ γʰ ] ≡ cʰ → γʰ ↓
  con↓ γʰ kγ = transp↓⁻ kγ tt* .∧e₂

  getConAtom : (γʰ : CT) → (kγ : [ γʰ ] ≡ cʰ) → Atom
  getConAtom γʰ kγ = γʰ ! (con↓ γʰ kγ)

  conKind : (γʰ : CT) → (kγ : [ γʰ ] ≡ cʰ) → [ getConAtom γʰ kγ ]₀ ≡ ĉ
  conKind γʰ kγ = transp!⁻ kγ tt*

  getConΣ : (γʰ : CT) → (kγ : [ γʰ ] ≡ cʰ) → ConΣ
  getConΣ γʰ kγ = getConAtom γʰ kγ , conKind γʰ kγ

  getCon : (γʰ : CT) → (kγ : [ γʰ ] ≡ cʰ) → MA.Con
  getCon γʰ kγ = ConΣ→Con (getConΣ γʰ kγ)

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

  getTyΣ : (aʰ : CT) → (ka : [ aʰ ] ≡ tʰ) → TyΣ
  getTyΣ aʰ ka = getTyAtom aʰ ka , tyKind aʰ ka

  getTy : (aʰ : CT) → (ka : [ aʰ ] ≡ tʰ) → MA.Ty
  getTy aʰ ka = TyΣ→Ty (getTyΣ aʰ ka)

  [[x]]≡kʰ : ∀ xʰ → xʰ ↓ → [ [ xʰ ] ] ≡ kʰ
  [[x]]≡kʰ xʰ x↓ =
    mk≡↓ (∧i tt* , ∧i tt* , x↓) tt*
      ([[x]]₀≡k̂ (xʰ ! x↓))

  ∙ : CT
  ∙ = return ∙₀

  ▷ : CT → CT → CT
  ▷ γʰ aʰ =
    γʰ >>= λ γ →
    aʰ >>= λ a →
    assume ([ γ ]₀ ≡ ĉ) λ kγ →
    assume ([ a ]₀ ≡ t̂) λ ka →
    assume (ty₁₀ a ka ≡ γ) λ ka₁ →
    return (▷₀ γ a kγ ka ka₁)

  ▷⁻-γ : ∀ γʰ aʰ → (▷ γʰ aʰ) ↓ → γʰ ↓
  ▷⁻-γ γʰ aʰ ▷↓ = ▷↓ .∧e₁

  ▷⁻-a : ∀ γʰ aʰ → (▷ γʰ aʰ) ↓ → aʰ ↓
  ▷⁻-a γʰ aʰ ▷↓ = ▷↓ .∧e₂ .∧e₁

  ▷⁻-kγ : ∀ γʰ aʰ → (▷↓ : ▷ γʰ aʰ ↓) → [ γʰ ! (▷⁻-γ γʰ aʰ ▷↓) ]₀ ≡ ĉ
  ▷⁻-kγ γʰ aʰ ▷↓ = ▷↓ .∧e₂ .∧e₂ .∧e₁

  ▷⁻-ka : ∀ γʰ aʰ → (▷↓ : ▷ γʰ aʰ ↓) → [ aʰ ! (▷⁻-a γʰ aʰ ▷↓) ]₀ ≡ t̂
  ▷⁻-ka γʰ aʰ ▷↓ = ▷↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  ▷⁻-ka₁ : ∀ γʰ aʰ
    → (▷↓ : ▷ γʰ aʰ ↓)
    → ty₁₀ (aʰ ! (▷⁻-a γʰ aʰ ▷↓)) (▷⁻-ka γʰ aʰ ▷↓)
      ≡ γʰ ! (▷⁻-γ γʰ aʰ ▷↓)
  ▷⁻-ka₁ γʰ aʰ ▷↓ = ▷↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  ▷≡return : ∀ γ̂ â
    → (kγ : [ γ̂ ]₀ ≡ ĉ)
    → (ka : [ â ]₀ ≡ t̂)
    → (ka₁ : ty₁₀ â ka ≡ γ̂)
    → ▷ (return γ̂) (return â) ≡ return (▷₀ γ̂ â kγ ka ka₁)
  ▷≡return γ̂ â kγ ka ka₁ =
    mk≡↓ (∧i tt* , ∧i tt* , ∧i kγ , ∧i ka , ∧i ka₁ , tt*) tt* refl

  u : CT → CT
  u γʰ =
    γʰ >>= λ γ →
    assume ([ γ ]₀ ≡ ĉ) λ kγ →
    return (u₀ γ kγ)

  u≡return : ∀ γ̂
    → (kγ : [ γ̂ ]₀ ≡ ĉ)
    → u (return γ̂) ≡ return (u₀ γ̂ kγ)
  u≡return γ̂ kγ = mk≡↓ (∧i tt* , ∧i kγ , tt*) tt* refl

  u⁻-γ : ∀ γʰ → u γʰ ↓ → γʰ ↓
  u⁻-γ γʰ u↓ = u↓ .∧e₁

  u⁻-kγ : ∀ γʰ → (u↓ : u γʰ ↓) → [ γʰ ! (u⁻-γ γʰ u↓) ]₀ ≡ ĉ
  u⁻-kγ γʰ u↓ = u↓ .∧e₂ .∧e₁

  ku : (γʰ : CT) → [ γʰ ] ≡ cʰ → [ u γʰ ] ≡ tʰ
  ku γʰ kγ = mk≡↓ (∧i tt* , ∧i con↓ γʰ kγ , ∧i conKind γʰ kγ , tt*) tt* refl

  u₁ : (γʰ : CT) → [ γʰ ] ≡ cʰ → ty₁ (u γʰ) ≡ γʰ
  u₁ γʰ kγ = mk≡↓ l↓ r↓ val≡
    where
    l↓ : ty₁ (u γʰ) ↓
    l↓ = ∧i (∧i con↓ γʰ kγ , ∧i conKind γʰ kγ , tt*) , ∧i transp!⁻ (ku γʰ kγ) tt* , tt*
    r↓ : γʰ ↓
    r↓ = con↓ γʰ kγ
    val≡ : ty₁ (u γʰ) ! l↓ ≡ γʰ ! r↓
    val≡ = u₁₀ (γʰ ! r↓) (conKind γʰ kγ)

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

  π⁻-γ : ∀ γʰ aʰ bʰ → π γʰ aʰ bʰ ↓ → γʰ ↓
  π⁻-γ γʰ aʰ bʰ π↓ = π↓ .∧e₁

  π⁻-a : ∀ γʰ aʰ bʰ → π γʰ aʰ bʰ ↓ → aʰ ↓
  π⁻-a γʰ aʰ bʰ π↓ = π↓ .∧e₂ .∧e₁

  π⁻-b : ∀ γʰ aʰ bʰ → π γʰ aʰ bʰ ↓ → bʰ ↓
  π⁻-b γʰ aʰ bʰ π↓ = π↓ .∧e₂ .∧e₂ .∧e₁

  π⁻-kγ : ∀ γʰ aʰ bʰ
    → (π↓ : π γʰ aʰ bʰ ↓)
    → [ γʰ ! (π⁻-γ γʰ aʰ bʰ π↓) ]₀ ≡ ĉ
  π⁻-kγ γʰ aʰ bʰ π↓ = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  π⁻-ka : ∀ γʰ aʰ bʰ
    → (π↓ : π γʰ aʰ bʰ ↓)
    → [ aʰ ! (π⁻-a γʰ aʰ bʰ π↓) ]₀ ≡ t̂
  π⁻-ka γʰ aʰ bʰ π↓ = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  π⁻-ka₁ : ∀ γʰ aʰ bʰ
    → (π↓ : π γʰ aʰ bʰ ↓)
    → ty₁₀ (aʰ ! (π⁻-a γʰ aʰ bʰ π↓)) (π⁻-ka γʰ aʰ bʰ π↓)
      ≡ γʰ ! (π⁻-γ γʰ aʰ bʰ π↓)
  π⁻-ka₁ γʰ aʰ bʰ π↓ = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  π⁻-kb : ∀ γʰ aʰ bʰ
    → (π↓ : π γʰ aʰ bʰ ↓)
    → [ bʰ ! (π⁻-b γʰ aʰ bʰ π↓) ]₀ ≡ t̂
  π⁻-kb γʰ aʰ bʰ π↓ = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  π⁻-kb₁ : ∀ γʰ aʰ bʰ
    → (π↓ : π γʰ aʰ bʰ ↓)
    → ty₁₀ (bʰ ! (π⁻-b γʰ aʰ bʰ π↓)) (π⁻-kb γʰ aʰ bʰ π↓)
      ≡ ▷₀ (γʰ ! (π⁻-γ γʰ aʰ bʰ π↓))
           (aʰ ! (π⁻-a γʰ aʰ bʰ π↓))
           (π⁻-kγ γʰ aʰ bʰ π↓)
           (π⁻-ka γʰ aʰ bʰ π↓)
           (π⁻-ka₁ γʰ aʰ bʰ π↓)
  π⁻-kb₁ γʰ aʰ bʰ π↓ = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁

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

  π∞⁻-γ : ∀ γʰ X bʰ → π∞ γʰ X bʰ ↓ → γʰ ↓
  π∞⁻-γ γʰ X bʰ π↓ = π↓ .∧e₁

  π∞⁻-b : ∀ γʰ X bʰ → π∞ γʰ X bʰ ↓ → (x : X) → bʰ x ↓
  π∞⁻-b γʰ X bʰ π↓ x = π↓ .∧e₂ .∧e₁ x

  π∞⁻-kγ : ∀ γʰ X bʰ
    → (π↓ : π∞ γʰ X bʰ ↓)
    → [ γʰ ! π∞⁻-γ γʰ X bʰ π↓ ]₀ ≡ ĉ
  π∞⁻-kγ γʰ X bʰ π↓ = π↓ .∧e₂ .∧e₂ .∧e₁

  π∞⁻-kb : ∀ γʰ X bʰ
    → (π↓ : π∞ γʰ X bʰ ↓)
    → (x : X)
    → [ bʰ x ! π∞⁻-b γʰ X bʰ π↓ x ]₀ ≡ t̂
  π∞⁻-kb γʰ X bʰ π↓ = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  π∞⁻-kb₁ : ∀ γʰ X bʰ
    → (π↓ : π∞ γʰ X bʰ ↓)
    → (x : X)
    → ty₁₀ (bʰ x ! π∞⁻-b γʰ X bʰ π↓ x) (π∞⁻-kb γʰ X bʰ π↓ x)
    ≡ γʰ ! π∞⁻-γ γʰ X bʰ π↓
  π∞⁻-kb₁ γʰ X bʰ π↓ x = π↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁ x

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

  σ⁻-γ : ∀ γʰ aʰ bʰ → σ γʰ aʰ bʰ ↓ → γʰ ↓
  σ⁻-γ γʰ aʰ bʰ σ↓ = σ↓ .∧e₁

  σ⁻-a : ∀ γʰ aʰ bʰ → σ γʰ aʰ bʰ ↓ → aʰ ↓
  σ⁻-a γʰ aʰ bʰ σ↓ = σ↓ .∧e₂ .∧e₁

  σ⁻-b : ∀ γʰ aʰ bʰ → σ γʰ aʰ bʰ ↓ → bʰ ↓
  σ⁻-b γʰ aʰ bʰ σ↓ = σ↓ .∧e₂ .∧e₂ .∧e₁

  σ⁻-kγ : ∀ γʰ aʰ bʰ
    → (σ↓ : σ γʰ aʰ bʰ ↓)
    → [ γʰ ! (σ⁻-γ γʰ aʰ bʰ σ↓) ]₀ ≡ ĉ
  σ⁻-kγ γʰ aʰ bʰ σ↓ = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  σ⁻-ka : ∀ γʰ aʰ bʰ
    → (σ↓ : σ γʰ aʰ bʰ ↓)
    → [ aʰ ! (σ⁻-a γʰ aʰ bʰ σ↓) ]₀ ≡ t̂
  σ⁻-ka γʰ aʰ bʰ σ↓ = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  σ⁻-ka₁ : ∀ γʰ aʰ bʰ
    → (σ↓ : σ γʰ aʰ bʰ ↓)
    → ty₁₀ (aʰ ! (σ⁻-a γʰ aʰ bʰ σ↓)) (σ⁻-ka γʰ aʰ bʰ σ↓)
      ≡ γʰ ! (σ⁻-γ γʰ aʰ bʰ σ↓)
  σ⁻-ka₁ γʰ aʰ bʰ σ↓ = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  σ⁻-kb : ∀ γʰ aʰ bʰ
    → (σ↓ : σ γʰ aʰ bʰ ↓)
    → [ bʰ ! (σ⁻-b γʰ aʰ bʰ σ↓) ]₀ ≡ t̂
  σ⁻-kb γʰ aʰ bʰ σ↓ = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  σ⁻-kb₁ : ∀ γʰ aʰ bʰ
    → (σ↓ : σ γʰ aʰ bʰ ↓)
    → ty₁₀ (bʰ ! (σ⁻-b γʰ aʰ bʰ σ↓)) (σ⁻-kb γʰ aʰ bʰ σ↓)
      ≡ ▷₀ (γʰ ! (σ⁻-γ γʰ aʰ bʰ σ↓))
           (aʰ ! (σ⁻-a γʰ aʰ bʰ σ↓))
           (σ⁻-kγ γʰ aʰ bʰ σ↓)
           (σ⁻-ka γʰ aʰ bʰ σ↓)
           (σ⁻-ka₁ γʰ aʰ bʰ σ↓)
  σ⁻-kb₁ γʰ aʰ bʰ σ↓ = σ↓ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₂ .∧e₁

  ▷-observable : ∀ γʰ aʰ → ([ ▷ γʰ aʰ ] ≡ cʰ ∨ [ ▷ γʰ aʰ ] ≡ tʰ) → [ ▷ γʰ aʰ ] ≡ cʰ
  ▷-observable γʰ aʰ (∨i₁ k▷') = k▷'
  ▷-observable γʰ aʰ (∨i₂ k▷') = ⊥e (cʰ≢tʰ (trans (sym kc) k▷'))
    where
    ▷↓ : ▷ γʰ aʰ ↓
    ▷↓ = []⁻ (▷ γʰ aʰ) (transp↓⁻ k▷' tt*)
    kc : [ ▷ γʰ aʰ ] ≡ cʰ
    kc = mk≡↓ (∧i tt* , ▷↓) tt*
      (k▷₀ (γʰ ! (▷⁻-γ γʰ aʰ ▷↓)) (aʰ ! (▷⁻-a γʰ aʰ ▷↓))
        (▷⁻-kγ γʰ aʰ ▷↓) (▷⁻-ka γʰ aʰ ▷↓) (▷⁻-ka₁ γʰ aʰ ▷↓))

  u-observable : ∀ γʰ → ([ u γʰ ] ≡ cʰ ∨ [ u γʰ ] ≡ tʰ) → [ u γʰ ] ≡ tʰ
  u-observable γʰ (∨i₂ ku') = ku'
  u-observable γʰ (∨i₁ ku') = ⊥e (cʰ≢tʰ (trans (sym ku') kt))
    where
    u↓ : u γʰ ↓
    u↓ = []⁻ (u γʰ) (transp↓⁻ ku' tt*)
    kt : [ u γʰ ] ≡ tʰ
    kt = mk≡↓ (∧i tt* , u↓) tt*
      (ku₀ (γʰ ! (u⁻-γ γʰ u↓)) (u⁻-kγ γʰ u↓))

  π-observable : ∀ γʰ aʰ bʰ
    → ([ π γʰ aʰ bʰ ] ≡ cʰ ∨ [ π γʰ aʰ bʰ ] ≡ tʰ)
    → [ π γʰ aʰ bʰ ] ≡ tʰ
  π-observable γʰ aʰ bʰ (∨i₂ kπ') = kπ'
  π-observable γʰ aʰ bʰ (∨i₁ kπ') = ⊥e (cʰ≢tʰ (trans (sym kπ') kt))
    where
    π↓ : π γʰ aʰ bʰ ↓
    π↓ = []⁻ (π γʰ aʰ bʰ) (transp↓⁻ kπ' tt*)
    kt : [ π γʰ aʰ bʰ ] ≡ tʰ
    kt = mk≡↓ (∧i tt* , π↓) tt*
      (kπ₀ (γʰ ! (π⁻-γ γʰ aʰ bʰ π↓))
        (aʰ ! (π⁻-a γʰ aʰ bʰ π↓)) (bʰ ! (π⁻-b γʰ aʰ bʰ π↓))
        (π⁻-kγ γʰ aʰ bʰ π↓) (π⁻-ka γʰ aʰ bʰ π↓)
        (π⁻-ka₁ γʰ aʰ bʰ π↓) (π⁻-kb γʰ aʰ bʰ π↓)
        (π⁻-kb₁ γʰ aʰ bʰ π↓))

  π∞-observable : ∀ γʰ X bʰ
    → ([ π∞ γʰ X bʰ ] ≡ cʰ ∨ [ π∞ γʰ X bʰ ] ≡ tʰ)
    → [ π∞ γʰ X bʰ ] ≡ tʰ
  π∞-observable γʰ X bʰ (∨i₂ kπ∞') = kπ∞'
  π∞-observable γʰ X bʰ (∨i₁ kπ∞') = ⊥e (cʰ≢tʰ (trans (sym kπ∞') kt))
    where
    π∞↓ : π∞ γʰ X bʰ ↓
    π∞↓ = []⁻ (π∞ γʰ X bʰ) (transp↓⁻ kπ∞' tt*)
    kt : [ π∞ γʰ X bʰ ] ≡ tʰ
    kt = mk≡↓ (∧i tt* , π∞↓) tt*
      (kπ∞₀ (γʰ ! (π∞⁻-γ γʰ X bʰ π∞↓)) X
            (λ x → bʰ x  ! π∞⁻-b γʰ X bʰ π∞↓ x)
            (π∞⁻-kγ γʰ X bʰ π∞↓) 
            (π∞⁻-kb γʰ X bʰ π∞↓)
            (π∞⁻-kb₁ γʰ X bʰ π∞↓))

  σ-observable : ∀ γʰ aʰ bʰ
    → ([ σ γʰ aʰ bʰ ] ≡ cʰ ∨ [ σ γʰ aʰ bʰ ] ≡ tʰ)
    → [ σ γʰ aʰ bʰ ] ≡ tʰ
  σ-observable γʰ aʰ bʰ (∨i₂ kσ') = kσ'
  σ-observable γʰ aʰ bʰ (∨i₁ kσ') = ⊥e (cʰ≢tʰ (trans (sym kσ') kt))
    where
    σ↓ : σ γʰ aʰ bʰ ↓
    σ↓ = []⁻ (σ γʰ aʰ bʰ) (transp↓⁻ kσ' tt*)
    kt : [ σ γʰ aʰ bʰ ] ≡ tʰ
    kt = mk≡↓ (∧i tt* , σ↓) tt*
      (kσ₀ (γʰ ! (σ⁻-γ γʰ aʰ bʰ σ↓))
        (aʰ ! (σ⁻-a γʰ aʰ bʰ σ↓)) (bʰ ! (σ⁻-b γʰ aʰ bʰ σ↓))
        (σ⁻-kγ γʰ aʰ bʰ σ↓) (σ⁻-ka γʰ aʰ bʰ σ↓)
        (σ⁻-ka₁ γʰ aʰ bʰ σ↓) (σ⁻-kb γʰ aʰ bʰ σ↓)
        (σ⁻-kb₁ γʰ aʰ bʰ σ↓))

  k∙ : [ ∙ ] ≡ cʰ
  k∙ = mk≡↓ (∧i tt* , tt*) tt* refl

  kk̂ : [ kʰ ] ≡ kʰ
  kk̂ = mk≡↓ (∧i tt* , tt*) tt* refl

  kĉ : [ cʰ ] ≡ kʰ
  kĉ = mk≡↓ (∧i tt* , tt*) tt* refl

  kt̂ : [ tʰ ] ≡ kʰ
  kt̂ = mk≡↓ (∧i tt* , tt*) tt* refl

  k▷ : (γʰ aʰ : CT)
    → [ γʰ ] ≡ cʰ
    → [ aʰ ] ≡ tʰ
    → ty₁ aʰ ≡ γʰ
    → [ ▷ γʰ aʰ ] ≡ cʰ
  k▷ γʰ aʰ kγ ka ka₁ = mk≡↓ q tt* val≡
    where
    q : [ ▷ γʰ aʰ ] ↓
    q = ∧i tt* , ∧i con↓ γʰ kγ , ∧i ty↓ aʰ ka , ∧i conKind γʰ kγ , ∧i tyKind aʰ ka , ∧i getTy₁-kind γʰ aʰ kγ ka ka₁ , tt*
    val≡ : [ ▷ γʰ aʰ ] ! q ≡ cʰ ! tt*
    val≡ = k▷₀ (γʰ ! (con↓ γʰ kγ)) (aʰ ! (ty↓ aʰ ka)) (conKind γʰ kγ) (tyKind aʰ ka) (getTy₁-kind γʰ aʰ kγ ka ka₁)

  kπ : (γʰ aʰ bʰ : CT)
    → [ γʰ ] ≡ cʰ
    → [ aʰ ] ≡ tʰ
    → ty₁ aʰ ≡ γʰ
    → [ bʰ ] ≡ tʰ
    → ty₁ bʰ ≡ ▷ γʰ aʰ
    → [ π γʰ aʰ bʰ ] ≡ tʰ
  kπ γʰ aʰ bʰ kγ ka ka₁ kb kb₁ = mk≡↓ l↓ tt* val≡
    where
    π↓ : π γʰ aʰ bʰ ↓
    π↓ = ∧i con↓ γʰ kγ , ∧i ty↓ aʰ ka , ∧i ty↓ bʰ kb , ∧i conKind γʰ kγ , ∧i tyKind aʰ ka , ∧i getTy₁-kind γʰ aʰ kγ ka ka₁ , ∧i tyKind bʰ kb , ∧i getTy₁-kind (▷ γʰ aʰ) bʰ (k▷ γʰ aʰ kγ ka ka₁) kb kb₁ , tt*
    l↓ : [ π γʰ aʰ bʰ ] ↓
    l↓ = ∧i tt* , ∧i π⁻-γ γʰ aʰ bʰ π↓ , ∧i π⁻-a γʰ aʰ bʰ π↓ , ∧i π⁻-b γʰ aʰ bʰ π↓ , ∧i π⁻-kγ γʰ aʰ bʰ π↓ , ∧i π⁻-ka γʰ aʰ bʰ π↓ , ∧i π⁻-ka₁ γʰ aʰ bʰ π↓ , ∧i π⁻-kb γʰ aʰ bʰ π↓ , ∧i π⁻-kb₁ γʰ aʰ bʰ π↓ , tt*
    val≡ : [ π γʰ aʰ bʰ ] ! l↓ ≡ tʰ ! tt*
    val≡ = kπ₀ (γʰ ! (π⁻-γ γʰ aʰ bʰ π↓)) (aʰ ! (π⁻-a γʰ aʰ bʰ π↓)) (bʰ ! (π⁻-b γʰ aʰ bʰ π↓)) (π⁻-kγ γʰ aʰ bʰ π↓) (π⁻-ka γʰ aʰ bʰ π↓) (π⁻-ka₁ γʰ aʰ bʰ π↓) (π⁻-kb γʰ aʰ bʰ π↓) (π⁻-kb₁ γʰ aʰ bʰ π↓)

  π₁ : (γʰ aʰ bʰ : CT)
    → [ π γʰ aʰ bʰ ] ≡ tʰ
    → ty₁ (π γʰ aʰ bʰ) ≡ γʰ
  π₁ γʰ aʰ bʰ kπ = mk≡↓ l↓ r↓ val≡
    where
    mutual
      [πγab]↓ : [ π γʰ aʰ bʰ ] ↓
      [πγab]↓ = transp↓⁻ kπ tt*
      π↓ : π γʰ aʰ bʰ ↓
      π↓ = []⁻ (π γʰ aʰ bʰ) [πγab]↓
      l↓ : ty₁ (π γʰ aʰ bʰ) ↓
      l↓ = ∧i π↓ , ∧i transp!⁻ kπ tt* , tt*
      r↓ : γʰ ↓
      r↓ = π⁻-γ γʰ aʰ bʰ π↓
      val≡ : ty₁ (π γʰ aʰ bʰ) ! l↓ ≡ γʰ ! r↓
      val≡ = π₁₀ (γʰ ! r↓) (aʰ ! (π⁻-a γʰ aʰ bʰ π↓)) (bʰ ! (π⁻-b γʰ aʰ bʰ π↓)) (π⁻-kγ γʰ aʰ bʰ π↓) (π⁻-ka γʰ aʰ bʰ π↓) (π⁻-ka₁ γʰ aʰ bʰ π↓) (π⁻-kb γʰ aʰ bʰ π↓) (π⁻-kb₁ γʰ aʰ bʰ π↓)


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

  π∞₁ : (γʰ : CT) (X : Set) (bʰ : X → CT)
    → [ π∞ γʰ X bʰ ] ≡ tʰ
    → ty₁ (π∞ γʰ X bʰ) ≡ γʰ
  π∞₁ γʰ X bʰ kπ∞ = mk≡↓ l↓ r↓ val≡
    where
    l↓ : ty₁ (π∞ γʰ X bʰ) ↓
    l↓ = ∧i ty↓ (π∞ γʰ X bʰ) kπ∞ ,
         ∧i refl , tt*
    r↓ : γʰ ↓
    r↓ = π∞⁻-γ γʰ X bʰ (ty↓ (π∞ γʰ X bʰ) kπ∞)
    val≡ : ty₁ (π∞ γʰ X bʰ) ! l↓ ≡ γʰ ! r↓
    val≡ =
      π∞₁₀ (γʰ ! π∞⁻-γ γʰ X bʰ (ty↓ (π∞ γʰ X bʰ) kπ∞)) X
           (λ x → bʰ x ! π∞⁻-b γʰ X bʰ (ty↓ (π∞ γʰ X bʰ) kπ∞) x)
           (π∞⁻-kγ γʰ X bʰ (ty↓ (π∞ γʰ X bʰ) kπ∞))
           (π∞⁻-kb γʰ X bʰ (ty↓ (π∞ γʰ X bʰ) kπ∞))
           (π∞⁻-kb₁ γʰ X bʰ (ty↓ (π∞ γʰ X bʰ) kπ∞))

  π∞-γ : (γ : CT) (X : Set) (b : X → CT)
    → [ π∞ γ X b ] ≡ tʰ → [ γ ] ≡ cʰ
  π∞-γ γ X b kπ∞ = mk≡↓ ([]↓ γ γ↓) tt* (π∞⁻-kγ γ X b π↓)
    where
    [π∞γ]↓ : [ π∞ γ X b ] ↓
    [π∞γ]↓ = transp↓⁻ kπ∞ tt*
    π↓ : π∞ γ X b ↓
    π↓ = []⁻ (π∞ γ X b) [π∞γ]↓
    γ↓ : γ ↓
    γ↓ = π∞⁻-γ γ X b π↓

  π∞-b : (γ : CT) (X : Set) (b : X → CT)
    → [ π∞ γ X b ] ≡ tʰ → (x : X) → [ b x ] ≡ tʰ
  π∞-b γ X b kπ∞ x = mk≡↓ ([]↓ (b x) b↓) tt* (π∞⁻-kb γ X b π↓ x)
    where
    [π∞γ]↓ : [ π∞ γ X b ] ↓
    [π∞γ]↓ = transp↓⁻ kπ∞ tt*
    π↓ : π∞ γ X b ↓
    π↓ = []⁻ (π∞ γ X b) [π∞γ]↓
    b↓ : b x ↓
    b↓ = π∞⁻-b γ X b π↓ x

  π∞-b₁ : (γ : CT) (X : Set) (b : X → CT)
    → [ π∞ γ X b ] ≡ tʰ
    → (x : X) → ty₁ (b x) ≡ γ
  π∞-b₁ γ X b kπ∞ x = mk≡↓ l↓ r↓ (π∞⁻-kb₁ γ X b π↓ x)
    where
    [π∞γ]↓ : [ π∞ γ X b ] ↓
    [π∞γ]↓ = transp↓⁻ kπ∞ tt*
    π↓ : π∞ γ X b ↓
    π↓ = []⁻ (π∞ γ X b) [π∞γ]↓
    b↓ : b x ↓
    b↓ = π∞⁻-b γ X b π↓ x
    γ↓ : γ ↓
    γ↓ = π∞⁻-γ γ X b π↓
    l↓ : ty₁ (b x) ↓
    l↓ = ∧i b↓ , ∧i π∞⁻-kb γ X b π↓ x , tt*
    r↓ : γ ↓
    r↓ = γ↓

  kσ : (γʰ aʰ bʰ : CT)
    → [ γʰ ] ≡ cʰ
    → [ aʰ ] ≡ tʰ
    → ty₁ aʰ ≡ γʰ
    → [ bʰ ] ≡ tʰ
    → ty₁ bʰ ≡ ▷ γʰ aʰ
    → [ σ γʰ aʰ bʰ ] ≡ tʰ
  kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁ = mk≡↓ l↓ tt* val≡
    where
    σ↓ : σ γʰ aʰ bʰ ↓
    σ↓ = ∧i con↓ γʰ kγ , ∧i ty↓ aʰ ka , ∧i ty↓ bʰ kb , ∧i conKind γʰ kγ , ∧i tyKind aʰ ka , ∧i getTy₁-kind γʰ aʰ kγ ka ka₁ , ∧i tyKind bʰ kb , ∧i getTy₁-kind (▷ γʰ aʰ) bʰ (k▷ γʰ aʰ kγ ka ka₁) kb kb₁ , tt*
    l↓ : [ σ γʰ aʰ bʰ ] ↓
    l↓ = ∧i tt* , ∧i σ⁻-γ γʰ aʰ bʰ σ↓ , ∧i σ⁻-a γʰ aʰ bʰ σ↓ , ∧i σ⁻-b γʰ aʰ bʰ σ↓ , ∧i σ⁻-kγ γʰ aʰ bʰ σ↓ , ∧i σ⁻-ka γʰ aʰ bʰ σ↓ , ∧i σ⁻-ka₁ γʰ aʰ bʰ σ↓ , ∧i σ⁻-kb γʰ aʰ bʰ σ↓ , ∧i σ⁻-kb₁ γʰ aʰ bʰ σ↓ , tt*
    val≡ : [ σ γʰ aʰ bʰ ] ! l↓ ≡ tʰ ! tt*
    val≡ = kσ₀ (γʰ ! (σ⁻-γ γʰ aʰ bʰ σ↓)) (aʰ ! (σ⁻-a γʰ aʰ bʰ σ↓)) (bʰ ! (σ⁻-b γʰ aʰ bʰ σ↓)) (σ⁻-kγ γʰ aʰ bʰ σ↓) (σ⁻-ka γʰ aʰ bʰ σ↓) (σ⁻-ka₁ γʰ aʰ bʰ σ↓) (σ⁻-kb γʰ aʰ bʰ σ↓) (σ⁻-kb₁ γʰ aʰ bʰ σ↓)

  σ₁ : (γʰ aʰ bʰ : CT)
    → [ σ γʰ aʰ bʰ ] ≡ tʰ
    → ty₁ (σ γʰ aʰ bʰ) ≡ γʰ
  σ₁ γʰ aʰ bʰ kσ = mk≡↓ l↓ r↓ val≡
    where
    mutual
      [σγab]↓ : [ σ γʰ aʰ bʰ ] ↓
      [σγab]↓ = transp↓⁻ kσ tt*
      σ↓ : σ γʰ aʰ bʰ ↓
      σ↓ = []⁻ (σ γʰ aʰ bʰ) [σγab]↓
      l↓ : ty₁ (σ γʰ aʰ bʰ) ↓
      l↓ = ∧i σ↓ , ∧i transp!⁻ kσ tt* , tt*
      r↓ : γʰ ↓
      r↓ = σ⁻-γ γʰ aʰ bʰ σ↓
      val≡ : ty₁ (σ γʰ aʰ bʰ) ! l↓ ≡ γʰ ! r↓
      val≡ = σ₁₀ (γʰ ! r↓) (aʰ ! (σ⁻-a γʰ aʰ bʰ σ↓)) (bʰ ! (σ⁻-b γʰ aʰ bʰ σ↓)) (σ⁻-kγ γʰ aʰ bʰ σ↓) (σ⁻-ka γʰ aʰ bʰ σ↓) (σ⁻-ka₁ γʰ aʰ bʰ σ↓) (σ⁻-kb γʰ aʰ bʰ σ↓) (σ⁻-kb₁ γʰ aʰ bʰ σ↓)

  σ▷ : (γʰ aʰ bʰ : CT)
    → [ γʰ ] ≡ cʰ
    → [ aʰ ] ≡ tʰ
    → ty₁ aʰ ≡ γʰ
    → [ bʰ ] ≡ tʰ
    → ty₁ bʰ ≡ ▷ γʰ aʰ
    → ▷ (▷ γʰ aʰ) bʰ ≡ ▷ γʰ (σ γʰ aʰ bʰ)
  σ▷ γʰ aʰ bʰ kγ ka ka₁ kb kb₁ = mk≡↓ pq qq val≡
    where
    kδ : [ ▷ γʰ aʰ ] ≡ cʰ
    kδ = k▷ γʰ aʰ kγ ka ka₁
    qq : ▷ γʰ (σ γʰ aʰ bʰ) ↓
    qq = ∧i con↓ γʰ kγ , ∧i ty↓ (σ γʰ aʰ bʰ) (kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁) , ∧i conKind γʰ kγ , ∧i tyKind (σ γʰ aʰ bʰ) (kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁) , ∧i getTy₁-kind γʰ (σ γʰ aʰ bʰ) kγ (kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁) (σ₁ γʰ aʰ bʰ (kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁)) , tt*
    pq : ▷ (▷ γʰ aʰ) bʰ ↓
    pq = ∧i con↓ (▷ γʰ aʰ) kδ , ∧i ty↓ bʰ kb , ∧i conKind (▷ γʰ aʰ) kδ , ∧i tyKind bʰ kb , ∧i getTy₁-kind (▷ γʰ aʰ) bʰ kδ kb kb₁ , tt*
    val≡ : ▷ (▷ γʰ aʰ) bʰ ! pq ≡ ▷ γʰ (σ γʰ aʰ bʰ) ! qq
    val≡ = σ▷₀ (γʰ ! (con↓ γʰ kγ)) (aʰ ! (ty↓ aʰ ka)) (bʰ ! (ty↓ bʰ kb)) (conKind γʰ kγ) (tyKind aʰ ka) (getTy₁-kind γʰ aʰ kγ ka ka₁) (tyKind bʰ kb) (getTy₁-kind (▷ γʰ aʰ) bʰ kδ kb kb₁)

  σπ : (γʰ aʰ bʰ dʰ : CT)
    → [ γʰ ] ≡ cʰ
    → [ aʰ ] ≡ tʰ
    → ty₁ aʰ ≡ γʰ
    → [ bʰ ] ≡ tʰ
    → ty₁ bʰ ≡ ▷ γʰ aʰ
    → [ dʰ ] ≡ tʰ
    → ty₁ dʰ ≡ ▷ (▷ γʰ aʰ) bʰ
    → π γʰ aʰ (π (▷ γʰ aʰ) bʰ dʰ) ≡ π γʰ (σ γʰ aʰ bʰ) dʰ
  σπ γʰ aʰ bʰ dʰ kγ ka ka₁ kb kb₁ kc kc₁ = mk≡↓ pq qq val≡
    where
    kδ : [ ▷ γʰ aʰ ] ≡ cʰ
    kδ = k▷ γʰ aʰ kγ ka ka₁
    kε : [ ▷ (▷ γʰ aʰ) bʰ ] ≡ cʰ
    kε = k▷ (▷ γʰ aʰ) bʰ kδ kb kb₁
    qq : π γʰ (σ γʰ aʰ bʰ) dʰ ↓
    qq = ∧i con↓ γʰ kγ , ∧i ty↓ (σ γʰ aʰ bʰ) (kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁) , ∧i ty↓ dʰ kc , ∧i conKind γʰ kγ , ∧i tyKind (σ γʰ aʰ bʰ) (kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁) , ∧i getTy₁-kind γʰ (σ γʰ aʰ bʰ) kγ (kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁) (σ₁ γʰ aʰ bʰ (kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁)) , ∧i tyKind dʰ kc , ∧i getTy₁-kind (▷ γʰ (σ γʰ aʰ bʰ)) dʰ (k▷ γʰ (σ γʰ aʰ bʰ) kγ (kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁) (σ₁ γʰ aʰ bʰ (kσ γʰ aʰ bʰ kγ ka ka₁ kb kb₁))) kc (substp (λ x → ty₁ dʰ ≡ x) (σ▷ γʰ aʰ bʰ kγ ka ka₁ kb kb₁) kc₁) , tt*
    pq : π γʰ aʰ (π (▷ γʰ aʰ) bʰ dʰ) ↓
    pq = ∧i con↓ γʰ kγ , ∧i ty↓ aʰ ka , ∧i ty↓ (π (▷ γʰ aʰ) bʰ dʰ) (kπ (▷ γʰ aʰ) bʰ dʰ kδ kb kb₁ kc kc₁) , ∧i conKind γʰ kγ , ∧i tyKind aʰ ka , ∧i getTy₁-kind γʰ aʰ kγ ka ka₁ , ∧i tyKind (π (▷ γʰ aʰ) bʰ dʰ) (kπ (▷ γʰ aʰ) bʰ dʰ kδ kb kb₁ kc kc₁) , ∧i getTy₁-kind (▷ γʰ aʰ) (π (▷ γʰ aʰ) bʰ dʰ) kδ (kπ (▷ γʰ aʰ) bʰ dʰ kδ kb kb₁ kc kc₁) (π₁ (▷ γʰ aʰ) bʰ dʰ (kπ (▷ γʰ aʰ) bʰ dʰ kδ kb kb₁ kc kc₁)) , tt*
    val≡ : π γʰ aʰ (π (▷ γʰ aʰ) bʰ dʰ) ! pq ≡ π γʰ (σ γʰ aʰ bʰ) dʰ ! qq
    val≡ = σπ₀ (γʰ ! (con↓ γʰ kγ)) (aʰ ! (ty↓ aʰ ka)) (bʰ ! (ty↓ bʰ kb)) (dʰ ! (ty↓ dʰ kc)) (conKind γʰ kγ) (tyKind aʰ ka) (getTy₁-kind γʰ aʰ kγ ka ka₁) (tyKind bʰ kb) (getTy₁-kind (▷ γʰ aʰ) bʰ kδ kb kb₁) (tyKind dʰ kc) (getTy₁-kind (▷ (▷ γʰ aʰ) bʰ) dʰ kε kc kc₁)

  ▷-γ : (γ a : CT) → [ ▷ γ a ] ≡ cʰ → [ γ ] ≡ cʰ
  ▷-γ γ a k▷' = mk≡↓ ([]↓ γ γ↓) tt* (▷⁻-kγ γ a ▷↓)
    where
    ▷↓ : ▷ γ a ↓
    ▷↓ = con↓ (▷ γ a) k▷'
    γ↓ : γ ↓
    γ↓ = ▷⁻-γ γ a ▷↓

  ▷-a : (γ a : CT) → [ ▷ γ a ] ≡ cʰ → [ a ] ≡ tʰ
  ▷-a γ a k▷' = mk≡↓ ([]↓ a a↓) tt* (▷⁻-ka γ a ▷↓)
    where
    ▷↓ : ▷ γ a ↓
    ▷↓ = con↓ (▷ γ a) k▷'
    a↓ : a ↓
    a↓ = ▷⁻-a γ a ▷↓

  ▷-a₁ : (γ a : CT) → [ ▷ γ a ] ≡ cʰ → ty₁ a ≡ γ
  ▷-a₁ γ a k▷' = mk≡↓ l↓ r↓ (▷⁻-ka₁ γ a ▷↓)
    where
    ▷↓ : ▷ γ a ↓
    ▷↓ = con↓ (▷ γ a) k▷'
    a↓ : a ↓
    a↓ = ▷⁻-a γ a ▷↓
    γ↓ : γ ↓
    γ↓ = ▷⁻-γ γ a ▷↓
    l↓ : ty₁ a ↓
    l↓ = ∧i a↓ , ∧i ▷⁻-ka γ a ▷↓ , tt*
    r↓ : γ ↓
    r↓ = γ↓

  record ▷-Data (γ a : CT) : Prop (lsuc ℓA) where
    field
      γ↓ : γ ↓
      a↓ : a ↓
      kγ : [ γ ] ≡ cʰ
      ka : [ a ] ≡ tʰ
      ka₁ : ty₁ a ≡ γ

  ▷-down : ∀ γ a → [ ▷ γ a ] ≡ cʰ → ▷ γ a ↓
  ▷-down γ a k▷ = []⁻ (▷ γ a) (transp↓⁻ k▷ tt*)

  ▷-view : ∀ γ a → [ ▷ γ a ] ≡ cʰ → ▷-Data γ a
  ▷-view γ a k▷ = record
    { γ↓ = ▷⁻-γ γ a (▷-down γ a k▷)
    ; a↓ = ▷⁻-a γ a (▷-down γ a k▷)
    ; kγ = ▷-γ γ a k▷
    ; ka = ▷-a γ a k▷
    ; ka₁ = ▷-a₁ γ a k▷
    }

  ▷-Observable→▷-View : ∀ γ a
    → ([ ▷ γ a ] ≡ cʰ ∨ [ ▷ γ a ] ≡ tʰ)
    → ▷-Data γ a
  ▷-Observable→▷-View γ a observable =
    ▷-view γ a (▷-observable γ a observable)

  u-γ : (γ : CT) → [ u γ ] ≡ tʰ → [ γ ] ≡ cʰ
  u-γ γ ku' = mk≡↓ ([]↓ γ γ↓) tt* (u⁻-kγ γ u↓)
    where
      [uγ]↓ : [ u γ ] ↓
      [uγ]↓ = transp↓⁻ ku' tt*
      u↓ : u γ ↓
      u↓ = []⁻ (u γ) [uγ]↓
      γ↓ : γ ↓
      γ↓ = u⁻-γ γ u↓

  π-γ : (γ a b : CT) → [ π γ a b ] ≡ tʰ → [ γ ] ≡ cʰ
  π-γ γ a b kπ' = mk≡↓ ([]↓ γ γ↓) tt* (π⁻-kγ γ a b π↓)
    where
      [πγab]↓ : [ π γ a b ] ↓
      [πγab]↓ = transp↓⁻ kπ' tt*
      π↓ : π γ a b ↓
      π↓ = []⁻ (π γ a b) [πγab]↓
      γ↓ : γ ↓
      γ↓ = π⁻-γ γ a b π↓

  π-a : (γ a b : CT) → [ π γ a b ] ≡ tʰ → [ a ] ≡ tʰ
  π-a γ a b kπ' = mk≡↓ ([]↓ a a↓) tt* (π⁻-ka γ a b π↓)
    where
      [πγab]↓ : [ π γ a b ] ↓
      [πγab]↓ = transp↓⁻ kπ' tt*
      π↓ : π γ a b ↓
      π↓ = []⁻ (π γ a b) [πγab]↓
      a↓ : a ↓
      a↓ = π⁻-a γ a b π↓

  π-a₁ : (γ a b : CT) → [ π γ a b ] ≡ tʰ → ty₁ a ≡ γ
  π-a₁ γ a b kπ' = mk≡↓ l↓ r↓ (π⁻-ka₁ γ a b π↓)
    where
      [πγab]↓ : [ π γ a b ] ↓
      [πγab]↓ = transp↓⁻ kπ' tt*
      π↓ : π γ a b ↓
      π↓ = []⁻ (π γ a b) [πγab]↓
      a↓ : a ↓
      a↓ = π⁻-a γ a b π↓
      γ↓ : γ ↓
      γ↓ = π⁻-γ γ a b π↓
      l↓ : ty₁ a ↓
      l↓ = ∧i a↓ , ∧i π⁻-ka γ a b π↓ , tt*
      r↓ : γ ↓
      r↓ = γ↓

  π-b : (γ a b : CT) → [ π γ a b ] ≡ tʰ → [ b ] ≡ tʰ
  π-b γ a b kπ' = mk≡↓ ([]↓ b b↓) tt* (π⁻-kb γ a b π↓)
    where
      [πγab]↓ : [ π γ a b ] ↓
      [πγab]↓ = transp↓⁻ kπ' tt*
      π↓ : π γ a b ↓
      π↓ = []⁻ (π γ a b) [πγab]↓
      b↓ : b ↓
      b↓ = π⁻-b γ a b π↓

  π-b₁ : (γ a b : CT) → [ π γ a b ] ≡ tʰ → ty₁ b ≡ ▷ γ a
  π-b₁ γ a b kπ' = mk≡↓ l↓ r↓ (π⁻-kb₁ γ a b π↓)
    where
      [πγab]↓ : [ π γ a b ] ↓
      [πγab]↓ = transp↓⁻ kπ' tt*
      π↓ : π γ a b ↓
      π↓ = []⁻ (π γ a b) [πγab]↓
      b↓ : b ↓
      b↓ = π⁻-b γ a b π↓
      δ↓ : ▷ γ a ↓
      δ↓ = ∧i π⁻-γ γ a b π↓ , ∧i π⁻-a γ a b π↓ , ∧i π⁻-kγ γ a b π↓ , ∧i π⁻-ka γ a b π↓ , ∧i π⁻-ka₁ γ a b π↓ , tt*
      l↓ : ty₁ b ↓
      l↓ = ∧i b↓ , ∧i π⁻-kb γ a b π↓ , tt*
      r↓ : ▷ γ a ↓
      r↓ = δ↓

  σ-γ : (γ a b : CT) → [ σ γ a b ] ≡ tʰ → [ γ ] ≡ cʰ
  σ-γ γ a b kσ' = mk≡↓ ([]↓ γ γ↓) tt* (σ⁻-kγ γ a b σ↓)
    where
      [σγab]↓ : [ σ γ a b ] ↓
      [σγab]↓ = transp↓⁻ kσ' tt*
      σ↓ : σ γ a b ↓
      σ↓ = []⁻ (σ γ a b) [σγab]↓
      γ↓ : γ ↓
      γ↓ = σ⁻-γ γ a b σ↓

  σ-a : (γ a b : CT) → [ σ γ a b ] ≡ tʰ → [ a ] ≡ tʰ
  σ-a γ a b kσ' = mk≡↓ ([]↓ a a↓) tt* (σ⁻-ka γ a b σ↓)
    where
      [σγab]↓ : [ σ γ a b ] ↓
      [σγab]↓ = transp↓⁻ kσ' tt*
      σ↓ : σ γ a b ↓
      σ↓ = []⁻ (σ γ a b) [σγab]↓
      a↓ : a ↓
      a↓ = σ⁻-a γ a b σ↓

  σ-a₁ : (γ a b : CT) → [ σ γ a b ] ≡ tʰ → ty₁ a ≡ γ
  σ-a₁ γ a b kσ' = mk≡↓ l↓ r↓ (σ⁻-ka₁ γ a b σ↓)
    where
      [σγab]↓ : [ σ γ a b ] ↓
      [σγab]↓ = transp↓⁻ kσ' tt*
      σ↓ : σ γ a b ↓
      σ↓ = []⁻ (σ γ a b) [σγab]↓
      a↓ : a ↓
      a↓ = σ⁻-a γ a b σ↓
      γ↓ : γ ↓
      γ↓ = σ⁻-γ γ a b σ↓
      l↓ : ty₁ a ↓
      l↓ = ∧i a↓ , ∧i σ⁻-ka γ a b σ↓ , tt*
      r↓ : γ ↓
      r↓ = γ↓

  σ-b : (γ a b : CT) → [ σ γ a b ] ≡ tʰ → [ b ] ≡ tʰ
  σ-b γ a b kσ' = mk≡↓ ([]↓ b b↓) tt* (σ⁻-kb γ a b σ↓)
    where
      [σγab]↓ : [ σ γ a b ] ↓
      [σγab]↓ = transp↓⁻ kσ' tt*
      σ↓ : σ γ a b ↓
      σ↓ = []⁻ (σ γ a b) [σγab]↓
      b↓ : b ↓
      b↓ = σ⁻-b γ a b σ↓

  σ-b₁ : (γ a b : CT) → [ σ γ a b ] ≡ tʰ → ty₁ b ≡ ▷ γ a
  σ-b₁ γ a b kσ' = mk≡↓ l↓ r↓ (σ⁻-kb₁ γ a b σ↓)
    where
      [σγab]↓ : [ σ γ a b ] ↓
      [σγab]↓ = transp↓⁻ kσ' tt*
      σ↓ : σ γ a b ↓
      σ↓ = []⁻ (σ γ a b) [σγab]↓
      b↓ : b ↓
      b↓ = σ⁻-b γ a b σ↓
      δ↓ : ▷ γ a ↓
      δ↓ = ∧i σ⁻-γ γ a b σ↓ , ∧i σ⁻-a γ a b σ↓ , ∧i σ⁻-kγ γ a b σ↓ , ∧i σ⁻-ka γ a b σ↓ , ∧i σ⁻-ka₁ γ a b σ↓ , tt*
      l↓ : ty₁ b ↓
      l↓ = ∧i b↓ , ∧i σ⁻-kb γ a b σ↓ , tt*
      r↓ : ▷ γ a ↓
      r↓ = δ↓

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
    ; k∙ = k∙
    ; ▷ = ▷
    ; k▷ = k▷
    ; ▷-γ = ▷-γ
    ; ▷-a = ▷-a
    ; ▷-a₁ = ▷-a₁
    ; u = u
    ; ku = ku
    ; u₁ = u₁
    ; u-γ = u-γ
    ; π = π
    ; kπ = kπ
    ; π₁ = π₁
    ; π-γ = π-γ
    ; π-a = π-a
    ; π-a₁ = π-a₁
    ; π-b = π-b
    ; π-b₁ = π-b₁
    ; π∞ = π∞
    ; kπ∞ = kπ∞
    ; π∞₁ = π∞₁
    ; π∞-γ = π∞-γ
    ; π∞-b = π∞-b
    ; π∞-b₁ = π∞-b₁
    ; σ = σ
    ; kσ = kσ
    ; σ₁ = σ₁
    ; σ-γ = σ-γ
    ; σ-a = σ-a
    ; σ-a₁ = σ-a₁
    ; σ-b = σ-b
    ; σ-b₁ = σ-b₁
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

  θ-kc : (γ : GA.Atom) → GA.[ γ ]₀ ≡ GA.ĉ → GB.[ θ₀ γ ]₀ ≡ GB.ĉ
  θ-kc γ kγ = ≡.trans (≡.sym [ γ ]₀) (≡.cong θ₀ kγ)

  θ-ka : (a : GA.Atom) → GA.[ a ]₀ ≡ GA.t̂ → GB.[ θ₀ a ]₀ ≡ GB.t̂
  θ-ka a ka = ≡.trans (≡.sym [ a ]₀) (≡.cong θ₀ ka)

  ty₁₀ : ∀ a → (ka : GA.[ a ]₀ ≡ GA.t̂) → θ₀ (GA.ty₁₀ a ka) ≡ GB.ty₁₀ (θ₀ a) (θ-ka a ka)
  ty₁₀ (GA.ty a) ≡.refl = ≡.cong GB.con (≡.sym (f.ty₁ᴿ a))

  θ⁻-ka : (a : GA.Atom) → GB.[ θ₀ a ]₀ ≡ GB.t̂ → GA.[ a ]₀ ≡ GA.t̂
  θ⁻-ka (GA.ty a) kθa = refl

  ty₁ : ∀ x → θ (GA.ty₁ x) ≡ GB.ty₁ (θ x)
  ty₁ x* = mk≡ p q r
    where
    p : θ (GA.ty₁ x*) ↓ → GB.ty₁ (θ x*) ↓
    p (∧i tt* , ∧i x↓ , ∧i kx , tt*) =
      ∧i ∧i tt* , x↓ , ∧i θ-ka (x* ! x↓) kx , tt*
    q : GB.ty₁ (θ x*) ↓ → θ (GA.ty₁ x*) ↓
    q (∧i ∧i tt* , x↓ , ∧i kθx , tt*) =
      ∧i tt* , ∧i x↓ , ∧i θ⁻-ka (x* ! x↓) kθx , tt*
    r : ∀ l↓ r↓ → θ (GA.ty₁ x*) ! l↓ ≡ GB.ty₁ (θ x*) ! r↓
    r (∧i tt* , ∧i x↓ , ∧i kx , tt*)
      (∧i ∧i tt* , x↓' , ∧i kθx , tt*) = ty₁₀ (x* ! x↓) kx

  θ-ka₁ : (γ a : GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (ka : GA.[ a ]₀ ≡ GA.t̂)
    → GA.ty₁₀ a ka ≡ γ
    → GB.ty₁₀ (θ₀ a) (θ-ka a ka) ≡ θ₀ γ
  θ-ka₁ γ a kγ ka ka₁ = trans (sym (ty₁₀ a ka)) (≡.cong θ₀ ka₁)

  θ-▷₀ : (γ a : GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (ka : GA.[ a ]₀ ≡ GA.t̂)
    → (ka₁ : GA.ty₁₀ a ka ≡ γ)
    → θ₀ (GA.▷₀ γ a kγ ka ka₁)
    ≡ GB.▷₀ (θ₀ γ) (θ₀ a) (θ-kc γ kγ) (θ-ka a ka) (θ-ka₁ γ a kγ ka ka₁)
  θ-▷₀ (GA.con γ) (GA.ty a) ≡.refl ≡.refl ka₁ = ≡.cong GB.con (f.▷ᴿ γ a (GA.con-inj ka₁))

  θ-kb : (b : GA.Atom) → GA.[ b ]₀ ≡ GA.t̂ → GB.[ θ₀ b ]₀ ≡ GB.t̂
  θ-kb b kb = ≡.trans (≡.sym [ b ]₀) (≡.cong θ₀ kb)

  θ-kb₁ : (γ a b : GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (ka : GA.[ a ]₀ ≡ GA.t̂)
    → (ka₁ : GA.ty₁₀ a ka ≡ γ)
    → (kb : GA.[ b ]₀ ≡ GA.t̂)
    → GA.ty₁₀ b kb ≡ GA.▷₀ γ a kγ ka ka₁
    → GB.ty₁₀ (θ₀ b) (θ-kb b kb)
      ≡ GB.▷₀ (θ₀ γ) (θ₀ a) (θ-kc γ kγ) (θ-ka a ka) (θ-ka₁ γ a kγ ka ka₁)
  θ-kb₁ γ a b kγ ka ka₁ kb kb₁ =
    trans (sym (ty₁₀ b kb)) (trans (≡.cong θ₀ kb₁) (θ-▷₀ γ a kγ ka ka₁))

  θ-u₀ : (γ : GA.Atom) (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → θ₀ (GA.u₀ γ kγ) ≡ GB.u₀ (θ₀ γ) (θ-kc γ kγ)
  θ-u₀ (GA.con γ) kγ = ≡.cong GB.ty (f.uᴿ γ)

  θ-π₀ : (γ a b : GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (ka : GA.[ a ]₀ ≡ GA.t̂)
    → (ka₁ : GA.ty₁₀ a ka ≡ γ)
    → (kb : GA.[ b ]₀ ≡ GA.t̂)
    → (kb₁ : GA.ty₁₀ b kb ≡ GA.▷₀ γ a kγ ka ka₁)
    → θ₀ (GA.π₀ γ a b kγ ka ka₁ kb kb₁)
    ≡ GB.π₀ (θ₀ γ) (θ₀ a) (θ₀ b)
         (θ-kc γ kγ) (θ-ka a ka) (θ-ka₁ γ a kγ ka ka₁)
         (θ-kb b kb) (θ-kb₁ γ a b kγ ka ka₁ kb kb₁)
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
        (θ-kc γ kγ)
        (λ x → θ-ka (b x) (kb x))
        λ x → θ-ka₁ γ (b x) kγ (kb x) (b₁ x)
  θ-π∞₀ (GA.con γ) X b kγ kb b₁ =
    -- cong GB.ty {!f.π∞ᴿ γ X {!λ x → GA.Ty₀ (b x) (kb x)!} {!!}!} 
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
      ≡⟨ cong GB.ty (dcongsp (B.π∞ (GB.Con₀ (θ₀ (GA.con γ)) (θ-kc (GA.con γ) kγ)) X) (funExt (λ x → trans {!!} {!!}))) ⟩
    GB.ty (GB.MA.π∞ (GB.Con₀ (θ₀ (GA.con γ)) (θ-kc (GA.con γ) kγ)) X
            (λ x → GB.Ty₀ (θ₀ (b x)) (θ-ka (b x) (kb x)))
            (λ x →
               GB.Ty₀₁ (θ₀ (GA.con γ)) (θ₀ (b x)) (θ-kc (GA.con γ) kγ)
               (θ-ka (b x) (kb x)) (θ-ka₁ (GA.con γ) (b x) kγ (kb x) (b₁ x))))
      ≡⟨ refl ⟩
    GB.π∞₀ (θ₀ (GA.con γ)) X
        (λ x → θ₀ (b x) )
        (θ-kc (GA.con γ) kγ)
        (λ x → θ-ka (b x) (kb x))
        (λ x → θ-ka₁ (GA.con γ) (b x) kγ (kb x) (b₁ x)) ∎
    where
    open ≡-Reasoning
    p : (a : GA.Atom) 
      → (ka : GA.[ a ]₀ ≡ GA.t̂) 
      → (a₁ : GA.ty₁₀ a ka ≡ GA.con γ)
      → GA.con (A.ty₁ (GA.ty⁻ ka .fst))
      ≡ GA.ty₁₀ a ka 
    p (G₀.ty a) ka a₁ = refl

    u : f.tyᴿ (A.π∞ γ X (λ x → GA.ty⁻ (kb x) .fst)
              (λ x → GA.con-inj (trans (p (b x) (kb x) (b₁ x)) (b₁ x))))
      ≡ B.π∞ (f.conᴿ γ) X
             (λ x → f.tyᴿ {!b x!})
             {!λ x → ≡.trans
               (f.ty₁ᴿ {!b x!})
               (≡.cong f.conᴿ (GA.con-inj (trans (p (b x) (kb x) (b₁ x)) (b₁ x))))!}
    u = f.π∞ᴿ γ X {!b!}
                  {!λ x → (GA.con-inj (trans (p (b x) (kb x) (b₁ x)) (b₁ x)))!}

  θ-σ₀ : (γ a b : GA.Atom)
    → (kγ : GA.[ γ ]₀ ≡ GA.ĉ)
    → (ka : GA.[ a ]₀ ≡ GA.t̂)
    → (ka₁ : GA.ty₁₀ a ka ≡ γ)
    → (kb : GA.[ b ]₀ ≡ GA.t̂)
    → (kb₁ : GA.ty₁₀ b kb ≡ GA.▷₀ γ a kγ ka ka₁)
    → θ₀ (GA.σ₀ γ a b kγ ka ka₁ kb kb₁)
    ≡ GB.σ₀ (θ₀ γ) (θ₀ a) (θ₀ b)
         (θ-kc γ kγ) (θ-ka a ka) (θ-ka₁ γ a kγ ka ka₁)
         (θ-kb b kb) (θ-kb₁ γ a b kγ ka ka₁ kb kb₁)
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

  ▷ : ∀ (γ : GA.CT) (a : GA.CT)
    → W.Observable (G₀ A) (GA.▷ γ a)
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
      (θ-kc γ! kγ!) (θ-ka a! ka!) (θ-ka₁ γ! a! kγ! ka! ka₁!))
      ≡⟨ sym (GB.▷≡return (θ₀ γ!) (θ₀ a!)
        (θ-kc γ! kγ!) (θ-ka a! ka!) (θ-ka₁ γ! a! kγ! ka! ka₁!)) ⟩
    GB.▷ (return (θ₀ γ!)) (return (θ₀ a!))
      ≡⟨ cong₂ GB.▷ (sym θγ≡return) (sym θa≡return) ⟩
    GB.▷ (θ γʰ) (θ aʰ) ∎
    where
    open ≡-Reasoning
    view : GA.▷-Data γʰ aʰ
    view = GA.▷-Observable→▷-View γʰ aʰ observable
    module D = GA.▷-Data view
    kγ = D.kγ
    ka = D.ka
    ka₁ = D.ka₁
    γ! : GA.Atom
    γ! = γʰ ! (GA.con↓ γʰ kγ)
    a! : GA.Atom
    a! = aʰ ! (GA.ty↓ aʰ ka)
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.conKind γʰ kγ
    ka! : GA.[ a! ]₀ ≡ GA.t̂
    ka! = GA.tyKind aʰ ka
    ka₁! : GA.ty₁₀ a! ka! ≡ γ!
    ka₁! = GA.getTy₁-kind γʰ aʰ kγ ka ka₁
    γ≡return : γʰ ≡ return γ!
    γ≡return = x↓→return γʰ (GA.con↓ γʰ kγ)
    a≡return : aʰ ≡ return a!
    a≡return = x↓→return aʰ (GA.ty↓ aʰ ka)
    θγ≡return : θ γʰ ≡ return (θ₀ γ!)
    θγ≡return = trans (cong θ γ≡return) (map-beta θ₀ γ!)
    θa≡return : θ aʰ ≡ return (θ₀ a!)
    θa≡return = trans (cong θ a≡return) (map-beta θ₀ a!)

  u : ∀ (γ : GA.CT) → W.Observable (G₀ A) (GA.u γ) → θ (GA.u γ) ≡ GB.u (θ γ)
  u γʰ observable = mk≡↓ pq qq val≡
    where
    ku' = GA.u-observable γʰ observable
    kγ = GA.u-γ γʰ ku'
    γ! : GA.Atom
    γ! = γʰ ! (GA.con↓ γʰ kγ)
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.conKind γʰ kγ
    qq : (GB.u (θ γʰ)) ↓
    qq = ∧i ∧i tt* , GA.con↓ γʰ kγ ,
         ∧i θ-kc γ! kγ! ,
         tt*
    q : (GB.u (θ γʰ)) ↓ → (θ (GA.u γʰ)) ↓
    q _ = ∧i tt* ,
          ∧i GA.con↓ γʰ kγ ,
          ∧i kγ! ,
          tt*
    pq : (θ (GA.u γʰ)) ↓
    pq = q qq
    val≡ : θ (GA.u γʰ) ! pq ≡ GB.u (θ γʰ) ! qq
    val≡ = θ-u₀ γ! kγ!

  π : ∀ (γ : GA.CT) (a : GA.CT) (b : GA.CT)
    → W.Observable (G₀ A) (GA.π γ a b)
    → θ (GA.π γ a b) ≡ GB.π (θ γ) (θ a) (θ b)
  π γʰ aʰ bʰ observable = mk≡↓ pq qq val≡
    where
    kπ' = GA.π-observable γʰ aʰ bʰ observable
    kγ = GA.π-γ γʰ aʰ bʰ kπ'
    ka = GA.π-a γʰ aʰ bʰ kπ'
    ka₁ = GA.π-a₁ γʰ aʰ bʰ kπ'
    kb = GA.π-b γʰ aʰ bʰ kπ'
    kb₁ = GA.π-b₁ γʰ aʰ bʰ kπ'
    γ! : GA.Atom
    γ! = γʰ ! (GA.con↓ γʰ kγ)
    a! : GA.Atom
    a! = aʰ ! (GA.ty↓ aʰ ka)
    b! : GA.Atom
    b! = bʰ ! (GA.ty↓ bʰ kb)
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.conKind γʰ kγ
    ka! : GA.[ a! ]₀ ≡ GA.t̂
    ka! = GA.tyKind aʰ ka
    ka₁! : GA.ty₁₀ a! ka! ≡ γ!
    ka₁! = GA.getTy₁-kind γʰ aʰ kγ ka ka₁
    kb! : GA.[ b! ]₀ ≡ GA.t̂
    kb! = GA.tyKind bʰ kb
    kδ = GA.k▷ γʰ aʰ kγ ka ka₁
    kb₁! : GA.ty₁₀ b! kb! ≡ GA.▷₀ γ! a! kγ! ka! ka₁!
    kb₁! = GA.getTy₁-kind (GA.▷ γʰ aʰ) bʰ kδ kb kb₁
    qq : (GB.π (θ γʰ) (θ aʰ) (θ bʰ)) ↓
    qq = ∧i ∧i tt* , GA.con↓ γʰ kγ ,
         ∧i ∧i tt* , GA.ty↓ aʰ ka ,
         ∧i ∧i tt* , GA.ty↓ bʰ kb ,
         ∧i θ-kc γ! kγ! ,
         ∧i θ-ka a! ka! ,
         ∧i θ-ka₁ γ! a! kγ! ka! ka₁! ,
         ∧i θ-kb b! kb! ,
         ∧i θ-kb₁ γ! a! b! kγ! ka! ka₁! kb! kb₁! ,
         tt*
    q : (GB.π (θ γʰ) (θ aʰ) (θ bʰ)) ↓ → (θ (GA.π γʰ aʰ bʰ)) ↓
    q _ = ∧i tt* ,
          ∧i GA.con↓ γʰ kγ ,
          ∧i GA.ty↓ aʰ ka ,
          ∧i GA.ty↓ bʰ kb ,
          ∧i kγ! ,
          ∧i ka! ,
          ∧i ka₁! ,
          ∧i kb! ,
          ∧i kb₁! ,
          tt*
    pq : (θ (GA.π γʰ aʰ bʰ)) ↓
    pq = q qq
    val≡ : θ (GA.π γʰ aʰ bʰ) ! pq ≡ GB.π (θ γʰ) (θ aʰ) (θ bʰ) ! qq
    val≡ = θ-π₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!

  π∞ : ∀ (γ : GA.CT) (X : Set) (b : X → GA.CT)
    → W.Observable (G₀ A) (GA.π∞ γ X b)
    → θ (GA.π∞ γ X b) ≡ GB.π∞ (θ γ) X (λ x → θ (b x))
  π∞ γʰ X bʰ observable = mk≡↓ q p val≡
    where
    kπ' = GA.π∞-observable γʰ X bʰ observable
    kγ = GA.π∞-γ γʰ X bʰ kπ'
    kb = GA.π∞-b γʰ X bʰ kπ'
    kb₁ = GA.π∞-b₁ γʰ X bʰ kπ'
    γ! : GA.Atom
    γ! = γʰ ! (GA.con↓ γʰ kγ)
    b! : X → GA.Atom
    b! x = bʰ x ! (GA.ty↓ (bʰ x) (kb x))
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.conKind γʰ kγ
    kb! : ∀ x → GA.[ b! x ]₀ ≡ GA.t̂
    kb! x = GA.tyKind (bʰ x) (kb x)
    kb₁! : ∀ x → GA.ty₁₀ (b! x) (kb! x) ≡ γ!
    kb₁! x = GA.getTy₁-kind γʰ (bʰ x) kγ (kb x) (kb₁ x)
    p : GB.π∞ (θ γʰ) X (λ x → θ (bʰ x)) ↓
    p = ∧i ∧i tt* , GA.con↓ γʰ kγ ,
        ∧i (λ x → ∧i tt* , GA.ty↓ (bʰ x) (kb x)) ,
        ∧i θ-kc γ! kγ! ,
        ∧i (λ x → θ-ka (b! x) (kb! x)) ,
        ∧i (λ x → θ-ka₁ γ! (b! x) kγ! (kb! x) (kb₁! x)) ,
        tt*
    q : θ (GA.π∞ γʰ X bʰ) ↓
    q = ∧i tt* ,
          ∧i GA.con↓ γʰ kγ ,
          ∧i (λ x → GA.ty↓ (bʰ x) (kb x)) ,
          ∧i kγ! ,
          ∧i (λ x → kb! x) ,
          ∧i (λ x → kb₁! x) ,
          tt*
    val≡ : θ (GA.π∞ γʰ X bʰ) ! q ≡ GB.π∞ (θ γʰ) X (λ x → θ (bʰ x)) ! p
    val≡ = θ-π∞₀ γ! X b! kγ! kb! kb₁!

  σ : ∀ (γ : GA.CT) (a : GA.CT) (b : GA.CT)
    → W.Observable (G₀ A) (GA.σ γ a b)
    → θ (GA.σ γ a b) ≡ GB.σ (θ γ) (θ a) (θ b)
  σ γʰ aʰ bʰ observable = mk≡↓ pq qq val≡
    where
    kσ' = GA.σ-observable γʰ aʰ bʰ observable
    kγ = GA.σ-γ γʰ aʰ bʰ kσ'
    ka = GA.σ-a γʰ aʰ bʰ kσ'
    ka₁ = GA.σ-a₁ γʰ aʰ bʰ kσ'
    kb = GA.σ-b γʰ aʰ bʰ kσ'
    kb₁ = GA.σ-b₁ γʰ aʰ bʰ kσ'
    γ! : GA.Atom
    γ! = γʰ ! (GA.con↓ γʰ kγ)
    a! : GA.Atom
    a! = aʰ ! (GA.ty↓ aʰ ka)
    b! : GA.Atom
    b! = bʰ ! (GA.ty↓ bʰ kb)
    kγ! : GA.[ γ! ]₀ ≡ GA.ĉ
    kγ! = GA.conKind γʰ kγ
    ka! : GA.[ a! ]₀ ≡ GA.t̂
    ka! = GA.tyKind aʰ ka
    ka₁! : GA.ty₁₀ a! ka! ≡ γ!
    ka₁! = GA.getTy₁-kind γʰ aʰ kγ ka ka₁
    kb! : GA.[ b! ]₀ ≡ GA.t̂
    kb! = GA.tyKind bʰ kb
    kδ = GA.k▷ γʰ aʰ kγ ka ka₁
    kb₁! : GA.ty₁₀ b! kb! ≡ GA.▷₀ γ! a! kγ! ka! ka₁!
    kb₁! = GA.getTy₁-kind (GA.▷ γʰ aʰ) bʰ kδ kb kb₁
    qq : (GB.σ (θ γʰ) (θ aʰ) (θ bʰ)) ↓
    qq = ∧i ∧i tt* , GA.con↓ γʰ kγ ,
         ∧i ∧i tt* , GA.ty↓ aʰ ka ,
         ∧i ∧i tt* , GA.ty↓ bʰ kb ,
         ∧i θ-kc γ! kγ! ,
         ∧i θ-ka a! ka! ,
         ∧i θ-ka₁ γ! a! kγ! ka! ka₁! ,
         ∧i θ-kb b! kb! ,
         ∧i θ-kb₁ γ! a! b! kγ! ka! ka₁! kb! kb₁! ,
         tt*
    q : (GB.σ (θ γʰ) (θ aʰ) (θ bʰ)) ↓ → (θ (GA.σ γʰ aʰ bʰ)) ↓
    q _ = ∧i tt* ,
          ∧i GA.con↓ γʰ kγ ,
          ∧i GA.ty↓ aʰ ka ,
          ∧i GA.ty↓ bʰ kb ,
          ∧i kγ! ,
          ∧i ka! ,
          ∧i ka₁! ,
          ∧i kb! ,
          ∧i kb₁! ,
          tt*
    pq : (θ (GA.σ γʰ aʰ bʰ)) ↓
    pq = q qq
    val≡ : θ (GA.σ γʰ aʰ bʰ) ! pq ≡ GB.σ (θ γʰ) (θ aʰ) (θ bʰ) ! qq
    val≡ = θ-σ₀ γ! a! b! kγ! ka! ka₁! kb! kb₁!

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
  id = W.mk≈ (λ x _ → id-θ x) (λ x _ → id-θ x)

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
  comp f g = W.mk≈ (λ x _ → comp-θ f g x) (λ x _ → comp-θ f g x)

  resp-θ₀ : ∀ {ℓA} {A B : M.Algebra ℓA} {f g : M.Hom A B} → f M.≈ g → (x : G₀.Atom A)
    → G₁.θ₀ f x ≡ G₁.θ₀ g x
  resp-θ₀ {f = f} {g} p (G₀.con γ) = ≡.cong G₀.con (p .M.con≡ γ)
  resp-θ₀ {f = f} {g} p (G₀.ty a) = ≡.cong G₀.ty (p .M.ty≡ a)
  resp-θ₀ p G₀.k̂ = ≡.refl
  resp-θ₀ p G₀.ĉ = ≡.refl
  resp-θ₀ p G₀.t̂ = ≡.refl

  resp-θ : ∀ {ℓA} {A B : M.Algebra ℓA} {f g : M.Hom A B}
    → f M.≈ g → (x : G₀.CT A) → G₁.θ f x ≡ G₁.θ g x
  resp-θ {B = B} p (P ⊢ x) =
    G₀.mkCT≡ B (λ q → q) (λ q → q)
      (λ q r → resp-θ₀ p (x (q .∧e₂)))

  resp : ∀ {ℓA} {A B : M.Algebra ℓA} {f g : M.Hom A B} → f M.≈ g → G₁ f W.≈ G₁ g
  resp p = W.mk≈ (λ x _ → resp-θ p x) (λ x _ → resp-θ p x)
