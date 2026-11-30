open import QIT.Prelude

module QIT.Examples.ConTy.MutualProjection
  ⦃ pathElim* : PathElim ⦄
  where

open import QIT.Prelude
open import QIT.Prop
open import QIT.Relation.Binary using (IsEquivalence)
open import QIT.Category.Base
open import QIT.Relation.Subset
open import QIT.Setoid
open import QIT.Functor.Base

infixr 9 _∘_
infix  4 _≈_

record Algebra ℓA : Set (lsuc ℓA) where
  field
    Con : Set ℓA
    Ty : Set ℓA
    ty₁ : Ty → Con
    ∙ : Con
    ▷ : ∀ (γ : Con) (a : Ty)
      → (a₁ : ty₁ a ≡ γ)
      → Con
    u  : (γ : Con) → Ty
    u₁ : (γ : Con) → ty₁ (u γ) ≡ γ
    π : (γ : Con) (a b : Ty)
      → (a₁ : ty₁ a ≡ γ)
      → (b₁ : ty₁ b ≡ ▷ γ a a₁)
      → Ty
    π₁ : (γ : Con) (a b : Ty)
      → (a₁ : ty₁ a ≡ γ)
      → (b₁ : ty₁ b ≡ ▷ γ a a₁)
      → ty₁ (π γ a b a₁ b₁) ≡ γ
    π∞ : (γ : Con) (X : Set) (b : X → Ty)
      → (b₁ : ∀ x → ty₁ (b x) ≡ γ)
      → Ty
    π∞₁ : (γ : Con) (X : Set) (b : X → Ty)
      → (b₁ : ∀ x → ty₁ (b x) ≡ γ)
      → ty₁ (π∞ γ X b b₁) ≡ γ
    σ : (γ : Con) (a b : Ty)
      → (a₁ : ty₁ a ≡ γ)
      → (b₁ : ty₁ b ≡ ▷ γ a a₁)
      → Ty
    σ₁ : (γ : Con) (a b : Ty)
      → (a₁ : ty₁ a ≡ γ)
      → (b₁ : ty₁ b ≡ ▷ γ a a₁)
      → ty₁ (σ γ a b a₁ b₁) ≡ γ
    σ▷ : (γ : Con) (a b : Ty)
      → (a₁ : ty₁ a ≡ γ)
      → (b₁ : ty₁ b ≡ ▷ γ a a₁)
      → ▷ (▷ γ a a₁) b b₁
      ≡ ▷ γ (σ γ a b a₁ b₁) (σ₁ γ a b a₁ b₁)
    σπ : (γ : Con) (a b c : Ty)
      → (a₁ : ty₁ a ≡ γ)
      → (b₁ : ty₁ b ≡ ▷ γ a a₁)
      → (c₁ : ty₁ c ≡ ▷ (▷ γ a a₁) b b₁)
      → π γ a (π (▷ γ a a₁) b c b₁ c₁)
            a₁ (π₁ (▷ γ a a₁) b c b₁ c₁)
      ≡ π γ (σ γ a b a₁ b₁) c
            (σ₁ γ a b a₁ b₁)
            (≡.trans c₁ (σ▷ γ a b a₁ b₁))



open Algebra public

LiftAlgebra : ∀ {ℓA} ℓB → Algebra ℓA → Algebra (ℓA ⊔ ℓB)
LiftAlgebra ℓB A = record
  { Con = Lift ℓB A.Con
  ; Ty = Lift ℓB A.Ty
  ; ty₁ = λ (lift a) → lift (A.ty₁ a)
  ; ∙ = lift A.∙
  ; ▷ = λ (lift γ) (lift a) a₁ → lift (A.▷ γ a (≡.cong lower a₁))
  ; u = λ (lift γ) → lift (A.u γ)
  ; u₁ = λ (lift γ) → ≡.cong lift (A.u₁ γ)
  ; π = λ (lift γ) (lift a) (lift b) a₁ b₁ →
      lift (A.π γ a b (≡.cong lower a₁) (≡.cong lower b₁))
  ; π₁ = λ (lift γ) (lift a) (lift b) a₁ b₁ →
      ≡.cong lift (A.π₁ γ a b (≡.cong lower a₁) (≡.cong lower b₁))
  ; π∞ = λ (lift γ) X b b₁ →
      lift (A.π∞ γ X (λ x → b x .lower) (λ x → ≡.cong lower (b₁ x)))
  ; π∞₁ = λ (lift γ) X b b₁ →
      ≡.cong lift (A.π∞₁ γ X (λ x → b x .lower) λ x → ≡.cong lower (b₁ x))
  ; σ = λ (lift γ) (lift a) (lift b) a₁ b₁ →
      lift (A.σ γ a b (≡.cong lower a₁) (≡.cong lower b₁))
  ; σ₁ = λ (lift γ) (lift a) (lift b) a₁ b₁ →
      ≡.cong lift (A.σ₁ γ a b (≡.cong lower a₁) (≡.cong lower b₁))
  ; σ▷ = λ (lift γ) (lift a) (lift b) a₁ b₁ →
      ≡.cong lift (A.σ▷ γ a b (≡.cong lower a₁) (≡.cong lower b₁))
  ; σπ = λ (lift γ) (lift a) (lift b) (lift c) a₁ b₁ c₁ →
      ≡.cong lift
        (A.σπ γ a b c
          (≡.cong lower a₁) (≡.cong lower b₁) (≡.cong lower c₁))
  }
  where
  module A = Algebra A



record Hom (A : Algebra ℓA) (B : Algebra ℓB) : Set (lsuc ℓA ⊔ lsuc ℓB) where
  private
    module A = Algebra A
    module B = Algebra B
  field
    conᴿ : A.Con → B.Con
    tyᴿ  : A.Ty → B.Ty
    ty₁ᴿ : ∀ a → B.ty₁ (tyᴿ a) ≡ conᴿ (A.ty₁ a)
    ∙ᴿ   : conᴿ A.∙ ≡ B.∙
    ▷ᴿ   : ∀ γ a
      → (a₁ : A.ty₁ a ≡ γ)
      → conᴿ (A.▷ γ a a₁) ≡ B.▷ (conᴿ γ) (tyᴿ a)
        (≡.trans (ty₁ᴿ a) (≡.cong conᴿ a₁))
    uᴿ   : ∀ γ → tyᴿ (A.u γ) ≡ B.u (conᴿ γ)
    πᴿ   : ∀ γ a b
      → (a₁ : A.ty₁ a ≡ γ)
      → (b₁ : A.ty₁ b ≡ A.▷ γ a a₁)
      → tyᴿ (A.π γ a b a₁ b₁)
      ≡ B.π (conᴿ γ) (tyᴿ a) (tyᴿ b)
        (≡.trans (ty₁ᴿ a) (≡.cong conᴿ a₁))
        (≡.trans (ty₁ᴿ b)
          (≡.trans (≡.cong conᴿ b₁) (▷ᴿ γ a a₁)))
    π∞ᴿ  : ∀ γ X (b : X → A.Ty)
      → (b₁ : ∀ x → A.ty₁ (b x) ≡ γ)
      → tyᴿ (A.π∞ γ X b b₁)
      ≡ B.π∞ (conᴿ γ) X (λ x → tyᴿ (b x))
        λ x → ≡.trans (ty₁ᴿ (b x)) (≡.cong conᴿ (b₁ x))
    σᴿ   : ∀ γ a b
      → (a₁ : A.ty₁ a ≡ γ)
      → (b₁ : A.ty₁ b ≡ A.▷ γ a a₁)
      → tyᴿ (A.σ γ a b a₁ b₁)
      ≡ B.σ (conᴿ γ) (tyᴿ a) (tyᴿ b)
        (≡.trans (ty₁ᴿ a) (≡.cong conᴿ a₁))
        (≡.trans (ty₁ᴿ b)
          (≡.trans (≡.cong conᴿ b₁) (▷ᴿ γ a a₁)))

open Hom public

Lift⇒ : ∀ {ℓA} ℓB (A : Algebra ℓA) → Hom A (LiftAlgebra ℓB A)
Lift⇒ ℓB A = record
  { conᴿ = lift
  ; tyᴿ = lift
  ; ty₁ᴿ = λ _ → ≡.refl
  ; ∙ᴿ = ≡.refl
  ; ▷ᴿ = λ _ _ _ → ≡.refl
  ; uᴿ = λ _ → ≡.refl
  ; πᴿ = λ _ _ _ _ _ → ≡.refl
  ; π∞ᴿ = λ _ _ _ _ → ≡.refl
  ; σᴿ = λ _ _ _ _ _ → ≡.refl
  }

Lift⇐ : ∀ {ℓA} ℓB (A : Algebra ℓA) → Hom (LiftAlgebra ℓB A) A
Lift⇐ ℓB A = record
  { conᴿ = lower
  ; tyᴿ = lower
  ; ty₁ᴿ = λ { (lift a) → ≡.refl }
  ; ∙ᴿ = ≡.refl
  ; ▷ᴿ = λ { (lift γ) (lift a) _ → ≡.refl }
  ; uᴿ = λ { (lift γ) → ≡.refl }
  ; πᴿ = λ { (lift γ) (lift a) (lift b) _ _ → ≡.refl }
  ; π∞ᴿ = λ { (lift γ) X b _ → ≡.refl }
  ; σᴿ = λ { (lift γ) (lift a) (lift b) _ _ → ≡.refl }
  }

id : ∀ {ℓA} {A} → Hom {ℓA} A A
id = record
  { conᴿ = λ γ → γ
  ; tyᴿ  = λ a → a
  ; ty₁ᴿ = λ _ → ≡.refl
  ; ∙ᴿ   = ≡.refl
  ; ▷ᴿ   = λ _ _ _ → ≡.refl
  ; uᴿ   = λ _ → ≡.refl
  ; πᴿ   = λ _ _ _ _ _ → ≡.refl
  ; π∞ᴿ  = λ _ _ _ _ → ≡.refl
  ; σᴿ   = λ _ _ _ _ _ → ≡.refl
  }

_∘_ : ∀ {A : Algebra ℓA} {B : Algebra ℓB} {C : Algebra ℓC}
    → Hom B C → Hom A B → Hom A C
_∘_ {A = A} {B} {C} g f = record
  { conᴿ = λ γ → g.conᴿ (f.conᴿ γ)
  ; tyᴿ  = λ a → g.tyᴿ (f.tyᴿ a)
  ; ty₁ᴿ = λ a → ≡.trans (g.ty₁ᴿ (f.tyᴿ a)) (≡.cong g.conᴿ (f.ty₁ᴿ a))
  ; ∙ᴿ   = ≡.trans (≡.cong g.conᴿ f.∙ᴿ) g.∙ᴿ
  ; ▷ᴿ   = λ γ a a₁ →
      ≡.trans
        (≡.cong g.conᴿ (f.▷ᴿ γ a a₁))
        (g.▷ᴿ (f.conᴿ γ) (f.tyᴿ a)
          (≡.trans (f.ty₁ᴿ a) (≡.cong f.conᴿ a₁)))
  ; uᴿ   = λ γ → ≡.trans (≡.cong g.tyᴿ (f.uᴿ γ)) (g.uᴿ (f.conᴿ γ))
  ; πᴿ   = λ γ a b a₁ b₁ →
      ≡.trans
        (≡.cong g.tyᴿ (f.πᴿ γ a b a₁ b₁))
        (g.πᴿ (f.conᴿ γ) (f.tyᴿ a) (f.tyᴿ b)
          (≡.trans (f.ty₁ᴿ a) (≡.cong f.conᴿ a₁))
          (≡.trans (f.ty₁ᴿ b)
            (≡.trans (≡.cong f.conᴿ b₁) (f.▷ᴿ γ a a₁))))
  ; π∞ᴿ  = λ γ X b b₁ →
      ≡.trans
        (≡.cong g.tyᴿ (f.π∞ᴿ γ X b b₁))
        (g.π∞ᴿ (f.conᴿ γ) X (λ x → f.tyᴿ (b x))
          (λ x → ≡.trans (f.ty₁ᴿ (b x)) (≡.cong f.conᴿ (b₁ x))))
  ; σᴿ   = λ γ a b a₁ b₁ →
      ≡.trans
        (≡.cong g.tyᴿ (f.σᴿ γ a b a₁ b₁))
        (g.σᴿ (f.conᴿ γ) (f.tyᴿ a) (f.tyᴿ b)
          (≡.trans (f.ty₁ᴿ a) (≡.cong f.conᴿ a₁))
          (≡.trans (f.ty₁ᴿ b)
            (≡.trans (≡.cong f.conᴿ b₁) (f.▷ᴿ γ a a₁))))
  }
  where
  module f = Hom f
  module g = Hom g

record _≈_ {A : Algebra ℓA} {B : Algebra ℓB} (f g : Hom A B) : Prop (ℓA ⊔ ℓB) where
  constructor mk≈
  module f = Hom f
  module g = Hom g
  field
    con≡ : ∀ γ → f.conᴿ γ ≡ g.conᴿ γ
    ty≡  : ∀ a → f.tyᴿ a ≡ g.tyᴿ a

open _≈_ public

Lift⇒⇐ : ∀ {ℓA} ℓB (A : Algebra ℓA)
  → (Lift⇒ ℓB A ∘ Lift⇐ ℓB A) ≈ id
Lift⇒⇐ ℓB A = mk≈ (λ { (lift γ) → ≡.refl }) (λ { (lift a) → ≡.refl })

Lift⇐⇒ : ∀ {ℓA} ℓB (A : Algebra ℓA)
  → (Lift⇐ ℓB A ∘ Lift⇒ ℓB A) ≈ id
Lift⇐⇒ ℓB A = mk≈ (λ γ → ≡.refl) (λ a → ≡.refl)

LiftHom : ∀ {ℓA ℓB} ℓC {A : Algebra ℓA} {B : Algebra ℓB}
  → Hom A B
  → Hom (LiftAlgebra (ℓA ⊔ ℓB ⊔ ℓC) A) (LiftAlgebra (ℓA ⊔ ℓB ⊔ ℓC) B)
LiftHom {ℓA} {ℓB} ℓC {A} {B} f =
  Lift⇒ (ℓA ⊔ ℓB ⊔ ℓC) B ∘ f ∘ Lift⇐ (ℓA ⊔ ℓB ⊔ ℓC) A

isEquiv≈ : ∀ {A : Algebra ℓA} {B : Algebra ℓB} → IsEquivalence (_≈_ {A = A} {B})
isEquiv≈ = record
  { refl = mk≈ (λ _ → ≡.refl) (λ _ → ≡.refl)
  ; sym = λ (mk≈ c t) → mk≈ (λ x → ≡.sym (c x)) (λ x → ≡.sym (t x))
  ; trans = λ (mk≈ c t) (mk≈ c' t') →
      mk≈ (λ x → ≡.trans (c x) (c' x)) (λ x → ≡.trans (t x) (t' x))
  }

module isEquiv≈ = IsEquivalence

HomSetoid : ∀ {ℓA ℓB} → (A : Algebra ℓA) (B : Algebra ℓB) → Setoid (lsuc ℓA ⊔ lsuc ℓB) (ℓA ⊔ ℓB)
HomSetoid A B = record
  { Carrier = Hom A B
  ; _≈_ = _≈_
  ; isEquivalence = isEquiv≈ }

∘-resp-≈ : ∀ {A : Algebra ℓA} {B : Algebra ℓB} {C : Algebra ℓC} {f h : Hom B C} {g i : Hom A B}
          → f ≈ h → g ≈ i → (f ∘ g) ≈ (h ∘ i)
∘-resp-≈ {f = f} {h} {g} {i} (mk≈ p pf) (mk≈ q qf) =
  mk≈
    (λ x → ≡.trans (≡.cong (f .conᴿ) (q x)) (p (i .conᴿ x)))
    (λ x → ≡.trans (≡.cong (f .tyᴿ) (qf x)) (pf (i .tyᴿ x)))

Cat : ∀ ℓA → Category (lsuc ℓA) (lsuc ℓA) ℓA
Cat ℓA = record
  { Obj       = Algebra ℓA
  ; _⇒_       = Hom
  ; _≈_       = _≈_
  ; id        = id
  ; _∘_       = _∘_
  ; assoc     = mk≈ (λ _ → ≡.refl) (λ _ → ≡.refl)
  ; sym-assoc = mk≈ (λ _ → ≡.refl) (λ _ → ≡.refl)
  ; identityˡ = mk≈ (λ _ → ≡.refl) (λ _ → ≡.refl)
  ; identityʳ = mk≈ (λ _ → ≡.refl) (λ _ → ≡.refl)
  ; identity² = mk≈ (λ _ → ≡.refl) (λ _ → ≡.refl)
  ; equiv     = isEquiv≈
  ; ∘-resp-≈  = ∘-resp-≈
  }

LiftFunctor : ∀ ℓA ℓB → Functor (Cat ℓA) (Cat (ℓA ⊔ ℓB))
LiftFunctor ℓA ℓB = record
  { ob = LiftAlgebra (ℓA ⊔ ℓB)
  ; hom = LiftHom (ℓA ⊔ ℓB)
  ; id = mk≈ (λ _ → ≡.refl) (λ _ → ≡.refl)
  ; comp = λ _ _ → mk≈ (λ _ → ≡.refl) (λ _ → ≡.refl)
  ; resp = λ p → mk≈
      (λ { (lift γ) → ≡.cong lift (p .con≡ γ) })
      (λ { (lift a) → ≡.cong lift (p .ty≡ a) })
  }
