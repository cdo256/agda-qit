open import QIT.Prelude

module QIT.Examples.ConTy.MutualWeaklyTagged
  ⦃ pathElim* : PathElim ⦄
  where

open import QIT.Prop
open import QIT.Logic
open import QIT.Relation.Subset
open import QIT.Relation.Base
open import QIT.Relation.Nullary
open import QIT.Relation.Binary using (IsEquivalence)
open import QIT.Category.Base

infix  4 _≈_
infixr 9 _∘_

record Algebra ℓX : Set (lsuc ℓX) where
  no-eta-equality
  field
    CT : Set ℓX
    [_] : CT → CT
    k̂ ĉ t̂ : CT
    ty₁ : CT → CT
    kty₁ : ∀ (a : CT)
      → [ a ] ≡ t̂
      → [ ty₁ a ] ≡ ĉ
    -- TODO: Should be called ty₁-a
    kty₁-a : ∀ (a : CT)
      → [ ty₁ a ] ≡ ĉ
      → [ a ] ≡ t̂

    kk̂ : [ k̂ ] ≡ k̂
    kĉ : [ ĉ ] ≡ k̂
    kt̂ : [ t̂ ] ≡ k̂
    ∙ : CT
    k∙ : [ ∙ ] ≡ ĉ
    ▷ : (γ : CT) (a : CT) → CT
    k▷ : (γ : CT) (a : CT)
      → [ γ ] ≡ ĉ
      → [ a ] ≡ t̂
      → ty₁ a ≡ γ
      → [ ▷ γ a ] ≡ ĉ
    ▷-γ : ∀ γ a
      → [ ▷ γ a ] ≡ ĉ
      → [ γ ] ≡ ĉ
    ▷-a : ∀ γ a
      → [ ▷ γ a ] ≡ ĉ
      → [ a ] ≡ t̂
    ▷-a₁ : ∀ γ a
      → [ ▷ γ a ] ≡ ĉ
      → ty₁ a ≡ γ
    u : (γ : CT) → CT
    ku : (γ : CT)
      → [ γ ] ≡ ĉ
      → [ u γ ] ≡ t̂ 
    u₁ : (γ : CT)
      → [ γ ] ≡ ĉ
      → ty₁ (u γ) ≡ γ
    u-γ : ∀ γ
      → [ u γ ] ≡ t̂
      → [ γ ] ≡ ĉ
    π : (γ : CT) (a : CT) (b : CT) → CT
    kπ : (γ : CT) (a : CT) (b : CT)
      → [ γ ] ≡ ĉ
      → [ a ] ≡ t̂
      → ty₁ a ≡ γ
      → [ b ] ≡ t̂
      → ty₁ b ≡ ▷ γ a
      → [ π γ a b ] ≡ t̂
    π₁ : (γ : CT) (a : CT) (b : CT)
      → [ π γ a b ] ≡ t̂
      → ty₁ (π γ a b) ≡ γ
    π-γ : (γ : CT) (a : CT) (b : CT)
      → [ π γ a b ] ≡ t̂
      → [ γ ] ≡ ĉ
    π-a : (γ : CT) (a : CT) (b : CT)
      → [ π γ a b ] ≡ t̂
      → [ a ] ≡ t̂
    π-a₁ : (γ : CT) (a : CT) (b : CT)
      → [ π γ a b ] ≡ t̂
      → ty₁ a ≡ γ
    π-b : (γ : CT) (a : CT) (b : CT)
      → [ π γ a b ] ≡ t̂
      → [ b ] ≡ t̂
    π-b₁ : (γ : CT) (a : CT) (b : CT)
      → [ π γ a b ] ≡ t̂
      → ty₁ b ≡ ▷ γ a
    π∞ : (γ : CT) (X : Set) (b : X → CT) → CT
    kπ∞ : (γ : CT) (X : Set) (b : X → CT)
      → [ γ ] ≡ ĉ
      → (∀ x → [ b x ] ≡ t̂)
      → (∀ x → ty₁ (b x) ≡ γ)
      → [ π∞ γ X b ] ≡ t̂
    π∞₁ : (γ : CT) (X : Set) (b : X → CT)
      → [ π∞ γ X b ] ≡ t̂
      → ty₁ (π∞ γ X b) ≡ γ
    π∞-γ : (γ : CT) (X : Set) (b : X → CT)
      → [ π∞ γ X b ] ≡ t̂
      → [ γ ] ≡ ĉ
    π∞-b : (γ : CT) (X : Set) (b : X → CT)
      → [ π∞ γ X b ] ≡ t̂
      → (x : X) → [ b x ] ≡ t̂
    π∞-b₁ : (γ : CT) (X : Set) (b : X → CT)
      → [ π∞ γ X b ] ≡ t̂
      → (x : X) → ty₁ (b x) ≡ γ
    σ : (γ : CT) (a : CT) (b : CT) → CT
    kσ : (γ : CT) (a : CT) (b : CT)
      → [ γ ] ≡ ĉ
      → [ a ] ≡ t̂
      → ty₁ a ≡ γ
      → [ b ] ≡ t̂
      → ty₁ b ≡ ▷ γ a
      → [ σ γ a b ] ≡ t̂
    σ₁ : (γ : CT) (a : CT) (b : CT)
      → [ σ γ a b ] ≡ t̂
      → ty₁ (σ γ a b) ≡ γ
    σ-γ : (γ : CT) (a : CT) (b : CT)
      → [ σ γ a b ] ≡ t̂
      → [ γ ] ≡ ĉ
    σ-a : (γ : CT) (a : CT) (b : CT)
      → [ σ γ a b ] ≡ t̂
      → [ a ] ≡ t̂
    σ-a₁ : (γ : CT) (a : CT) (b : CT)
      → [ σ γ a b ] ≡ t̂
      → ty₁ a ≡ γ
    σ-b : (γ : CT) (a : CT) (b : CT)
      → [ σ γ a b ] ≡ t̂
      → [ b ] ≡ t̂
    σ-b₁ : (γ : CT) (a : CT) (b : CT)
      → [ σ γ a b ] ≡ t̂
      → ty₁ b ≡ ▷ γ a
    σ▷ : (γ : CT) (a : CT) (b : CT)
      → [ γ ] ≡ ĉ
      → [ a ] ≡ t̂
      → ty₁ a ≡ γ
      → [ b ] ≡ t̂
      → ty₁ b ≡ ▷ γ a
      → ▷ (▷ γ a) b
      ≡ ▷ γ (σ γ a b)
    σπ : (γ : CT)
      → (a : CT)
      → (b : CT)
      → (c : CT)
      → [ γ ] ≡ ĉ
      → [ a ] ≡ t̂
      → ty₁ a ≡ γ
      → [ b ] ≡ t̂
      → ty₁ b ≡ ▷ γ a
      → [ c ] ≡ t̂
      → ty₁ c ≡ ▷ (▷ γ a) b
      → π γ a (π (▷ γ a) b c)
      ≡ π γ (σ γ a b) c

  data Observable (x : CT) : Prop ℓX where
    conᵒ : [ x ] ≡ ĉ → Observable x
    tyᵒ : [ x ] ≡ t̂ → Observable x


record AlgebraWithMotive  (M : Set ℓA) : Set (lsuc ℓA) where
  field
    DA : Algebra ℓA
  open Algebra DA public
  field
    motive : CT ≡ M

record Hom (A : Algebra ℓA) (B : Algebra ℓB) : Set (lsuc ℓA ⊔ lsuc ℓB) where
  no-eta-equality
  private
    module A = Algebra A
    module B = Algebra B
    open ≡
  field
    θ : A.CT → B.CT
    [_] : ∀ (x : A.CT) → θ (A.[ x ]) ≡ B.[ θ x ]
    k̂ : θ A.k̂ ≡ B.k̂
    ĉ : θ A.ĉ ≡ B.ĉ
    t̂ : θ A.t̂ ≡ B.t̂
    ty₁ : ∀ x → θ (A.ty₁ x) ≡ B.ty₁ (θ x)
    ∙ : θ A.∙ ≡ B.∙
    ▷ : ∀ (γ : A.CT) (a : A.CT)
      → A.Observable (A.▷ γ a)
      → θ (A.▷ γ a) ≡ B.▷ (θ γ) (θ a)
    u : ∀ (γ : A.CT)
      → A.Observable (A.u γ)
      → θ (A.u γ) ≡ B.u (θ γ)
    π : ∀ (γ : A.CT) (a : A.CT) (b : A.CT)
      → A.Observable (A.π γ a b)
      → θ (A.π γ a b) ≡ B.π (θ γ) (θ a) (θ b)
    π∞ : ∀ (γ : A.CT) (X : Set) (b : X → A.CT)
      → A.Observable (A.π∞ γ X b)
      → θ (A.π∞ γ X b) ≡ B.π∞ (θ γ) X (λ x → θ (b x))
    σ : ∀ (γ : A.CT) (a : A.CT) (b : A.CT)
      → A.Observable (A.σ γ a b)
      → θ (A.σ γ a b) ≡ B.σ (θ γ) (θ a) (θ b)
  obs : ∀ x → A.Observable x → B.Observable (θ x)
  obs x (A.conᵒ p) = B.conᵒ (trans (sym [ x ]) (trans (cong θ p) ĉ))
  obs x (A.tyᵒ p) = B.tyᵒ (trans (sym [ x ]) (trans (cong θ p) t̂))

id : ∀ {ℓA} {A : Algebra ℓA} → Hom A A
id = record
  { θ = λ x → x
  ; [_] = λ _ → ≡.refl
  ; k̂ = ≡.refl
  ; ĉ = ≡.refl
  ; t̂ = ≡.refl
  ; ty₁ = λ _ → ≡.refl
  ; ∙ = ≡.refl
  ; ▷ = λ _ _ _ → ≡.refl
  ; u = λ _ _ → ≡.refl
  ; π = λ _ _ _ _ → ≡.refl
  ; π∞ = λ _ _ _ _ → ≡.refl
  ; σ = λ _ _ _ _ → ≡.refl
  }

con-tag : ∀ {ℓA ℓB} {A : Algebra ℓA} {B : Algebra ℓB}
  → (h : Hom A B) → ∀ x
  → Algebra.[_] A x ≡ Algebra.ĉ A
  → Algebra.[_] B (Hom.θ h x) ≡ Algebra.ĉ B
con-tag {A = A} {B} h x kx =
  ≡.trans (≡.sym (h.[ x ])) (≡.trans (≡.cong h.θ kx) h.ĉ)
  where
  module A = Algebra A
  module B = Algebra B
  module h = Hom h

ty-tag : ∀ {ℓA ℓB} {A : Algebra ℓA} {B : Algebra ℓB}
  → (h : Hom A B) → ∀ x
  → Algebra.[_] A x ≡ Algebra.t̂ A
  → Algebra.[_] B (Hom.θ h x) ≡ Algebra.t̂ B
ty-tag {A = A} {B} h x kx =
  ≡.trans (≡.sym (h.[ x ])) (≡.trans (≡.cong h.θ kx) h.t̂)
  where
  module A = Algebra A
  module B = Algebra B
  module h = Hom h

observable-tag : ∀ {ℓA ℓB} {A : Algebra ℓA} {B : Algebra ℓB}
  → (h : Hom A B) → ∀ x → Algebra.Observable A x → Algebra.Observable B (Hom.θ h x)
observable-tag h x (Algebra.conᵒ kx) = Algebra.conᵒ (con-tag h x kx)
observable-tag h x (Algebra.tyᵒ kx) = Algebra.tyᵒ (ty-tag h x kx)

observable-subst : ∀ {ℓA ℓB} {A : Algebra ℓA} {B : Algebra ℓB}
  → (h : Hom A B) → ∀ x y
  → Hom.θ h x ≡ y → Algebra.Observable A x → Algebra.Observable B y
observable-subst {B = B} h x y p kx = substp (Algebra.Observable B) p (observable-tag h x kx)

_∘_ : ∀ {ℓA ℓB ℓC} {A : Algebra ℓA} {B : Algebra ℓB} {C : Algebra ℓC} → Hom B C → Hom A B → Hom A C
_∘_ {A = A} {B} {C} g f = record
  { θ = λ x → g.θ (f.θ x)
  ; [_] = λ x → ≡.trans (≡.cong g.θ (f.[_] x)) (g.[_] (f.θ x))
  ; k̂ = ≡.trans (≡.cong g.θ f.k̂) g.k̂
  ; ĉ = ≡.trans (≡.cong g.θ f.ĉ) g.ĉ
  ; t̂ = ≡.trans (≡.cong g.θ f.t̂) g.t̂
  ; ty₁ = λ x → ≡.trans (≡.cong g.θ (f.ty₁ x)) (g.ty₁ (f.θ x))
  ; ∙ = ≡.trans (≡.cong g.θ f.∙) g.∙
  ; ▷ = λ x a kx →
      ≡.trans (≡.cong g.θ (f.▷ x a kx))
        (g.▷ (f.θ x) (f.θ a)
          (observable-subst f (A.▷ x a) (B.▷ (f.θ x) (f.θ a))
            (f.▷ x a kx) kx))
  ; u = λ x kx →
      ≡.trans (≡.cong g.θ (f.u x kx))
        (g.u (f.θ x)
          (observable-subst f (A.u x) (B.u (f.θ x)) (f.u x kx) kx))
  ; π = λ x a b kx →
      ≡.trans (≡.cong g.θ (f.π x a b kx))
        (g.π (f.θ x) (f.θ a) (f.θ b)
          (observable-subst f (A.π x a b)
            (B.π (f.θ x) (f.θ a) (f.θ b)) (f.π x a b kx) kx))
  ; π∞ = λ x X b kx →
      ≡.trans (≡.cong g.θ (f.π∞ x X b kx))
        (g.π∞ (f.θ x) X (λ y → f.θ (b y))
          (observable-subst f (A.π∞ x X b)
            (B.π∞ (f.θ x) X (λ y → f.θ (b y)))
            (f.π∞ x X b kx) kx))
  ; σ = λ x a b kx →
      ≡.trans (≡.cong g.θ (f.σ x a b kx))
        (g.σ (f.θ x) (f.θ a) (f.θ b)
          (observable-subst f (A.σ x a b)
            (B.σ (f.θ x) (f.θ a) (f.θ b)) (f.σ x a b kx) kx))
  }
  where
  module A = Algebra A
  module B = Algebra B
  module C = Algebra C
  module f = Hom f
  module g = Hom g

record _≈_ {ℓA ℓB} {A : Algebra ℓA} {B : Algebra ℓB} (f g : Hom A B) : Prop (ℓA ⊔ ℓB) where
  constructor mk≈
  private module A = Algebra A
  module f = Hom f
  module g = Hom g
  field
    con≡ : ∀ x → A.[ x ] ≡ A.ĉ → f.θ x ≡ g.θ x
    ty≡ : ∀ x → A.[ x ] ≡ A.t̂ → f.θ x ≡ g.θ x

isEquiv≈ : ∀ {ℓA ℓB} {A : Algebra ℓA} {B : Algebra ℓB} → IsEquivalence (_≈_ {A = A} {B})
isEquiv≈ = record
  { refl = mk≈ (λ _ _ → ≡.refl) (λ _ _ → ≡.refl)
  ; sym = λ (mk≈ pc pt) → mk≈ (λ x kx → ≡.sym (pc x kx)) (λ x kx → ≡.sym (pt x kx))
  ; trans = λ (mk≈ pc pt) (mk≈ qc qt) →
      mk≈ (λ x kx → ≡.trans (pc x kx) (qc x kx))
          (λ x kx → ≡.trans (pt x kx) (qt x kx))
  }

open import QIT.Setoid

HomSetoid : ∀ {ℓA ℓB} (A : Algebra ℓA) (B : Algebra ℓB) → Setoid (lsuc ℓA ⊔ lsuc ℓB) (ℓA ⊔ ℓB)
HomSetoid A B = record
  { Carrier = Hom A B
  ; _≈_ = _≈_
  ; isEquivalence = isEquiv≈ }

∘-resp-≈ : ∀ {ℓA ℓB ℓC} {A : Algebra ℓA} {B : Algebra ℓB} {C : Algebra ℓC} {f h : Hom B C} {g i : Hom A B}
  → f ≈ h → g ≈ i → (f ∘ g) ≈ (h ∘ i)
∘-resp-≈ {A = A} {B} {f = f} {h} {g} {i} (mk≈ pc pt) (mk≈ qc qt) =
  mk≈
    (λ x kx → ≡.trans (≡.cong f.θ (qc x kx)) (pc (i.θ x) (con-tag i x kx)))
    (λ x kx → ≡.trans (≡.cong f.θ (qt x kx)) (pt (i.θ x) (ty-tag i x kx)))
  where
  module f = Hom f
  module g = Hom g
  module h = Hom h
  module i = Hom i

Cat : ∀ ℓX → Category (lsuc ℓX) (lsuc ℓX) ℓX
Cat ℓX = record
  { Obj = Algebra ℓX
  ; _⇒_ = Hom
  ; _≈_ = _≈_
  ; id = id
  ; _∘_ = _∘_
  ; assoc = mk≈ (λ _ _ → ≡.refl) (λ _ _ → ≡.refl)
  ; sym-assoc = mk≈ (λ _ _ → ≡.refl) (λ _ _ → ≡.refl)
  ; identityˡ = mk≈ (λ _ _ → ≡.refl) (λ _ _ → ≡.refl)
  ; identityʳ = mk≈ (λ _ _ → ≡.refl) (λ _ _ → ≡.refl)
  ; identity² = mk≈ (λ _ _ → ≡.refl) (λ _ _ → ≡.refl)
  ; equiv = isEquiv≈
  ; ∘-resp-≈ = ∘-resp-≈
  }

LiftAlgebra : ∀ {ℓX} ℓY → Algebra ℓX → Algebra (ℓX ⊔ ℓY)
LiftAlgebra ℓY A = record
  { CT = Lift ℓY A.CT
  ; [_] = λ (lift x) → lift (A.[ x ])
  ; k̂ = lift A.k̂
  ; ĉ = lift A.ĉ
  ; t̂ = lift A.t̂
  ; kk̂ = ↑ A.kk̂
  ; kĉ = ↑ A.kĉ
  ; kt̂ = ↑ A.kt̂
  ; ty₁ = λ (lift a) → lift (A.ty₁ a)
  ; kty₁ = λ (lift a) ka → ↑ A.kty₁ a (↓ ka)
  ; kty₁-a = λ (lift a) ka → ↑ A.kty₁-a a (↓ ka)
  ; ∙ = lift A.∙
  ; k∙ = ↑ A.k∙
  ; ▷ = λ (lift γ) (lift a) → lift (A.▷ γ a)
  ; k▷ = λ (lift γ) (lift a) kγ ka ka₁ → ↑ (A.k▷ γ a (↓ kγ) (↓ ka) (↓ ka₁))
  ; ▷-γ = λ (lift γ) (lift a) k▷ → ↑ (A.▷-γ γ a (↓ k▷))
  ; ▷-a = λ (lift γ) (lift a) k▷ → ↑ (A.▷-a γ a (↓ k▷))
  ; ▷-a₁ = λ (lift γ) (lift a) k▷ → ↑ (A.▷-a₁ γ a (↓ k▷))
  ; u = λ (lift γ) → lift (A.u γ)
  ; ku = λ (lift γ) kγ → ↑ (A.ku γ (↓ kγ))
  ; u₁ = λ (lift γ) kγ → ↑ (A.u₁ γ (↓ kγ))
  ; u-γ = λ (lift γ) ku → ↑ (A.u-γ γ (↓ ku))
  ; π = λ (lift γ) (lift a) (lift b) → lift (A.π γ a b)
  ; kπ = λ (lift γ) (lift a) (lift b) kγ ka ka₁ kb kb₁
       → ↑ (A.kπ γ a b (↓ kγ) (↓ ka) (↓ ka₁) (↓ kb) (↓ kb₁))
  ; π₁ = λ (lift γ) (lift a) (lift b) kπ
       → ↑ (A.π₁ γ a b (↓ kπ))
  ; π-γ = λ (lift γ) (lift a) (lift b) kπ
       → ↑ (A.π-γ γ a b (↓ kπ))
  ; π-a = λ (lift γ) (lift a) (lift b) kπ
       → ↑ (A.π-a γ a b (↓ kπ))
  ; π-a₁ = λ (lift γ) (lift a) (lift b) kπ
       → ↑ (A.π-a₁ γ a b (↓ kπ))
  ; π-b = λ (lift γ) (lift a) (lift b) kπ
       → ↑ (A.π-b γ a b (↓ kπ))
  ; π-b₁ = λ (lift γ) (lift a) (lift b) kπ
       → ↑ (A.π-b₁ γ a b (↓ kπ))
  ; π∞ = λ (lift γ) X b → lift (A.π∞ γ X λ x → b x .lower)
  ; kπ∞ = λ (lift γ) X b kγ kb kb₁
       → ↑ (A.kπ∞ γ X (λ x → b x .lower) (↓ kγ)
            (λ x → ↓ (kb x)) (λ x → ↓ (kb₁ x)))
  ; π∞₁ = λ (lift γ) X b kπ∞
       → ↑ (A.π∞₁ γ X (λ x → b x .lower) (↓ kπ∞))
  ; π∞-γ = λ (lift γ) X b kπ∞
       → ↑ (A.π∞-γ γ X (λ x → b x .lower) (↓ kπ∞))
  ; π∞-b = λ (lift γ) X b kπ∞ x
       → ↑ (A.π∞-b γ X (λ x → b x .lower) (↓ kπ∞) x)
  ; π∞-b₁ = λ (lift γ) X b kπ∞ x
       → ↑ (A.π∞-b₁ γ X (λ x → b x .lower) (↓ kπ∞) x)
  ; σ = λ (lift γ) (lift a) (lift b)
      → lift (A.σ γ a b)
  ; kσ = λ (lift γ) (lift a) (lift b) kγ ka ka₁ kb kb₁
       → ↑ (A.kσ γ a b (↓ kγ) (↓ ka) (↓ ka₁) (↓ kb) (↓ kb₁))
  ; σ₁ = λ (lift γ) (lift a) (lift b) kσ
       → ↑ (A.σ₁ γ a b (↓ kσ))
  ; σ-γ = λ (lift γ) (lift a) (lift b) kσ
       → ↑ (A.σ-γ γ a b (↓ kσ))
  ; σ-a = λ (lift γ) (lift a) (lift b) kσ
       → ↑ (A.σ-a γ a b (↓ kσ))
  ; σ-a₁ = λ (lift γ) (lift a) (lift b) kσ
       → ↑ (A.σ-a₁ γ a b (↓ kσ))
  ; σ-b = λ (lift γ) (lift a) (lift b) kσ
       → ↑ (A.σ-b γ a b (↓ kσ))
  ; σ-b₁ = λ (lift γ) (lift a) (lift b) kσ
       → ↑ (A.σ-b₁ γ a b (↓ kσ))
  ; σ▷ = λ (lift γ) (lift a) (lift b) kγ ka ka₁ kb kb₁
       → ↑ (A.σ▷ γ a b (↓ kγ) (↓ ka) (↓ ka₁) (↓ kb) (↓ kb₁))
  ; σπ = λ (lift γ) (lift a) (lift b) (lift c) kγ ka ka₁ kb kb₁ kc kc₁
       → ↑ (A.σπ γ a b c (↓ kγ) (↓ ka) (↓ ka₁) (↓ kb) (↓ kb₁) (↓ kc) (↓ kc₁))
  }
  where
  module A = Algebra A
  ↑_ : ∀ {x y : A.CT} (p : x ≡ y)
    → lift {ℓA' = ℓP} x ≡ lift {ℓA' = ℓP} y
  ↑ p = ≡.cong lift p
  ↓_ : ∀ {x y : Lift ℓP A.CT} (p : x ≡ y)
    → lower {ℓA' = ℓP} x ≡ lower {ℓA' = ℓP} y
  ↓ p = ≡.cong lower p

module Cat ℓA where
  open import QIT.Category.Morphism (Cat ℓA) public
  open import QIT.Category.Initial (Cat ℓA) public
