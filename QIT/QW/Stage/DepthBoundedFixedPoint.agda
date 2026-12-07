{-# OPTIONS --type-in-type #-}

open import QIT.Prelude
open import QIT.Prop
open import QIT.Function.Base
open import QIT.Plump.Algebra
open import QIT.Relation.Binary using (wf-rec)
open import QIT.QW.Signature
open import QIT.Relation.SetQuotient

-- Fiore--Pitts--Steenkamp's stages obtained by iterating the free term monad.
module QIT.QW.Stage.DepthBoundedFixedPoint
  ⦃ pathElim* : PathElim ⦄
  ⦃ a!c* : A!C ⦄
  ⦃ funExt* : FunExt ⦄
  ⦃ propExt* : PropExt ⦄
  ⦃ sq* : SetQuotients ⦄
  {ℓS ℓP ℓE ℓV}
  (sig : Sig ℓS ℓP ℓE ℓV)
  (Zᴬ : PlumpAlgebra (sig .Sig.S) (sig .Sig.P))
  where

open FunExt funExt*

open Sig sig
module Z = PlumpAlgebra Zᴬ
open import QIT.Plump.Properties Zᴬ
open import QIT.Plump.Size
open import QIT.QW.Equation S P ℓV

open import QIT.Container.StrictFunctor S P ℓ0
open import QIT.Functor.Base
module F = Functor F

Size = Z.Z

sizeStr : SizeStr Size
sizeStr = plumpSizeStr Zᴬ

open SizedTypes sizeStr public

Dᵇ-type : (i : Size) → Set _
Dᵇ-type i = Πᵇ i λ _ → Set ℓV

τᵇ-type : (i : Size) → Dᵇ-type i → Set _
τᵇ-type i Dᵇ =
  Πᵇ i λ j {j<i} →
  Πᵇ j λ k {k<j} →
  F.ob (Dᵇ k {<ᵇ<ᵇ j<i k<j}) → Dᵇ j {j<i}

record IdxStruct : Set _ where
  constructor mkIdxStruct
  field
    D : Size → Set ℓV
    τ : ∀ i → Πᵇ i λ j → F.ob (D j) → D i
open IdxStruct public

record IdxStructᵇ (i : Size) : Set _ where
  constructor mkIdxStructᵇ
  field
    Dᵇ : Dᵇ-type i
    τᵇ : τᵇ-type i Dᵇ
open IdxStructᵇ public

IdxStructᵇ-ext : ∀ {i} {A B : IdxStructᵇ i}
  → (p : Dᵇ A ≡ Dᵇ B)
  → subst (λ X → τᵇ-type i X) p (τᵇ A) ≡ τᵇ B
  → A ≡ B
IdxStructᵇ-ext {A = A} ≡.refl q = ≡.cong (mkIdxStructᵇ (Dᵇ A)) q

infixl 6 _↓_ _↓ᵇ_

_↓_ : IdxStruct → ∀ i → IdxStructᵇ i
(A ↓ i) .Dᵇ j = A .D j
(A ↓ i) .τᵇ j k {k<j} t = A .τ j k {k<j} t

_↓ᵇ_ : {i : Size} → IdxStructᵇ i → ∀ j {j<i : j <ᵇ i} → IdxStructᵇ j
((A ↓ᵇ j) {j<i}) .Dᵇ k {k<j} = A .Dᵇ k {<ᵇ<ᵇ j<i k<j}
((A ↓ᵇ j) {j<i}) .τᵇ k {k<j} = A .τᵇ k {<ᵇ<ᵇ j<i k<j}

restriction-restriction : ∀ {i} (A : IdxStructᵇ i) j {j<i} k {k<j}
  → (((A ↓ᵇ j) {j<i}) ↓ᵇ k) {k<j}
    ≡ (A ↓ᵇ k) {<ᵇ<ᵇ j<i k<j}
restriction-restriction A j {j<i} k {k<j} = ≡.refl

-- Raw inputs to stage i are terms over any strictly earlier stage.
Wᵇ : ∀ {i} → IdxStructᵇ i → Set _
Wᵇ {i} A = Σᵇ i λ j {j<i} → F.ob (Dᵇ A j {j<i})

-- Equations, monad units, and monad multiplication generate the stage quotient.
data Rᵇ {i : Size} (A : IdxStructᵇ i) : Wᵇ A → Wᵇ A → Prop _ where
  τεᵇ : ∀ᵇ i λ j {j<i} →
    (s : S)
    → (ρ : P s → Dᵇ A j {j<i})
    → Rᵇ A (pairᵇ j (ExprMap ρ (Ξ e .Equation.lhs)))
           (pairᵇ j (ExprMap ρ (Ξ e .Equation.rhs)))
  -- τεᵇ : ∀ᵇ i λ j {j<i} →
  --   (e : E)
  --   → (ρ : Ξ e .Equation.V → Dᵇ A j {j<i})
  --   → Rᵇ A (pairᵇ j (ExprMap ρ (Ξ e .Equation.lhs)))
  --          (pairᵇ j (ExprMap ρ (Ξ e .Equation.rhs)))
  τηᵇ : ∀ᵇ i λ j {j<i} → ∀ᵇ j λ k {k<j} →
    (t : F.ob (Dᵇ A k {<ᵇ<ᵇ j<i k<j}))
    → Rᵇ A (pairᵇ j (varᴱ (τᵇ A j {j<i} k {k<j} t)))
           (pairᵇ k {<ᵇ<ᵇ j<i k<j} t)
  τσᵇ : ∀ᵇ i λ j {j<i} → ∀ᵇ j λ k {k<j} →
    (s : S)
    → (f : P s → F.ob (Dᵇ A k {<ᵇ<ᵇ j<i k<j}))
    → Rᵇ A (pairᵇ k {<ᵇ<ᵇ j<i k<j} (supᴱ s f))
           (pairᵇ j (supᴱ s λ p → varᴱ (τᵇ A j {j<i} k {k<j} (f p))))

-- The next iterated-monad stage (FPS (6.1)).
◇ : ∀ {i} → IdxStructᵇ i → Set _
◇ A = Wᵇ A / Rᵇ A

-- Quotient classes transport coherently when the bounded structure changes.
quotient-transport : ∀ {i} {A B : IdxStructᵇ i} (p : A ≡ B)
  (x : Wᵇ A)
  → subst (λ X → ◇ X) p Q.[ x ]
    ≡ Q.[ subst Wᵇ p x ]
quotient-transport ≡.refl x = ≡.refl

-- A fixed structure identifies every stage with the quotient generated below it.
record FixedPoint (A : IdxStruct) : Set _ where
  field
    stage : ∀ i → D A i ≅ˢ ◇ (A ↓ i)
    τ-β : ∀ i j {j<i} (t : F.ob (D A j))
      → stage i .≅ˢ.to  (τ A i j {j<i} t)
      ≡ Q.[ pairᵇ j {j<i} t ]
open FixedPoint public

◇fix : IdxStruct → Set _
◇fix = FixedPoint

FixSizeStruct : Set _
FixSizeStruct = Σ IdxStruct FixedPoint

-- A bounded structure is fixed at every stage strictly below its bound.
-- The domain equality is boxed so it can be eliminated into Set-valued
-- recursive definitions.
record isFixSizeStructᵇ {i : Size} (A : IdxStructᵇ i) : Set _ where
  field
    stage : ∀ j {j<i}
      → Box (Dᵇ A j {j<i} ≡ ◇ ((A ↓ᵇ j) {j<i}))
    beta : ∀ j {j<i} k {k<j} (t : F.ob (Dᵇ A k {<ᵇ<ᵇ j<i k<j}))
      → subst (λ (X : Set ℓV) → X) (stage j {j<i} .unbox)
          (τᵇ A j {j<i} k {k<j} t)
          ≡ Q.[ pairᵇ k {k<j} t ]
open isFixSizeStructᵇ public

FixSizeStructᵇ : (i : Size) → Set _
FixSizeStructᵇ i = Σ (IdxStructᵇ i) isFixSizeStructᵇ

-- Restricting a bounded fixed structure yields bounded fixed structures.
FixSizeStructᵇ↓ᵇ : ∀ {i} (A : FixSizeStructᵇ i)
  → Πᵇ i λ j {j<i} → FixSizeStructᵇ j
FixSizeStructᵇ↓ᵇ (A , δ) j {j<i} = (A ↓ᵇ j) , δ↓
  where
  δ↓ : isFixSizeStructᵇ ((A ↓ᵇ j) {j<i})
  δ↓ = record
    { stage = λ k {k<j} → box
        (≡.trans
          ((δ .stage k {<ᵇ<ᵇ j<i k<j}) .unbox)
          (≡.cong ◇
            (≡.sym (restriction-restriction A j {j<i} k {k<j}))))
    ; beta = λ k {k<j} l {l<k} t → δ .beta k l t }

-- Fixed bounded structures are unique at each size.  The proof proceeds by
-- well-founded induction: compare all restrictions first, then use the two
-- fixed-point witnesses to compare domains and transition maps.
FixSizeStructᵇ-uniq :
  (i : Size)
  → (I I' : FixSizeStructᵇ i)
  → I ≡ I'
FixSizeStructᵇ-uniq = wf-rec Z._<_ Z.iswf< M hyp
  where
  M : Size → Prop _
  M i = (I I' : FixSizeStructᵇ i) → I ≡ I'

  hyp : ∀ i → (∀ j → j <ᵇ i → M j) → M i
  hyp i ih (A , δ) (A' , δ') =
    Σ≡ (IdxStructᵇ-ext domain-family-eq tau-eq) ≡.refl
    where
    -- Induction hypotheses identify the restrictions at every earlier size.
    restriction-eq : ∀ j {j<i}
      → (A ↓ᵇ j) {j<i} ≡ (A' ↓ᵇ j) {j<i}
    restriction-eq j {j<i} =
      ≡.cong proj₁
        (ih j j<i
          (FixSizeStructᵇ↓ᵇ (A , δ) j {j<i})
          (FixSizeStructᵇ↓ᵇ (A' , δ') j {j<i}))

    -- The first component of each fixed-point witness identifies domains.
    domain-eq : ∀ j {j<i}
      → Dᵇ A j {j<i} ≡ Dᵇ A' j {j<i}
    domain-eq j {j<i} =
      ≡.trans (p .unbox)
        (≡.trans
          (≡.cong ◇ (restriction-eq j {j<i}))
          (≡.sym (p' .unbox)))
      where
      p = δ .stage j {j<i}
      p' = δ' .stage j {j<i}

    domain-family-eq : Dᵇ A ≡ Dᵇ A'
    domain-family-eq =
      funExt λ j → funExtip λ p → domain-eq j {j<i = p}

    -- The second component identifies transition maps after transporting
    -- expressions and quotient representatives along domain-family-eq.
    tau-eq :
      subst (τᵇ-type i) domain-family-eq (τᵇ A)
        ≡ τᵇ A'
    tau-eq =
      funExt λ j →
      funExtip λ j<i →
      funExt λ k →
      funExtip λ k<j →
      funExt λ t →
      (r j {j<i} k {k<j} t)
      where
      r : ∀ᵇ i λ j {j<i}
        → ∀ᵇ j λ k {k<j}
        → (t : F.ob (Dᵇ A' k {<ᵇ<ᵇ j<i k<j}))
        → subst (τᵇ-type i) domain-family-eq (τᵇ A) j k t ≡ τᵇ A' j k t 
      r j {j<i} k {k<j} t =
        subst (τᵇ-type i) domain-family-eq (τᵇ A) j k t
          ≡⟨ transport-τ domain-family-eq (τᵇ A) j {j<i} k {k<j} t ⟩
        subst (λ (X : Set ℓV) → X)
          (≡.funExtip⁻ (≡.funExt⁻ domain-family-eq j) j<i)
          ((τᵇ A) j k
            (subst (λ (X : Set ℓV) → F.ob X)
              (≡.sym
                (≡.funExtip⁻
                  (≡.funExt⁻ domain-family-eq k)
                  (<ᵇ<ᵇ j<i k<j)))
              t))
          ≡⟨ bridge j {j<i} k {k<j} t ⟩
        τᵇ A' j k t ∎
        where
        open ≡.≡-Reasoning

        transport-τ : ∀ {X Y : Dᵇ-type i}
          (p : X ≡ Y) (f : τᵇ-type i X)
          (j : Size) {j<i} (k : Size) {k<j}
          (t : F.ob (Y k {<ᵇ<ᵇ j<i k<j}))
          → subst (τᵇ-type i) p f j {j<i} k {k<j} t
          ≡ subst (λ (X : Set ℓV) → X)
              (≡.funExtip⁻ (≡.funExt⁻ p j) j<i)
              (f j {j<i} k {k<j}
                (subst (λ (X : Set ℓV) → F.ob X)
                  (≡.sym
                    (≡.funExtip⁻
                      (≡.funExt⁻ p k)
                      (<ᵇ<ᵇ j<i k<j)))
                  t))
        transport-τ ≡.refl f j k t = ≡.refl

        pair-transport : ∀ (j : Size) {j<i} (k : Size) {k<j}
          {X Y : IdxStructᵇ j}
          (p : X ≡ Y)
          (e : Dᵇ X k {k<j} ≡ Dᵇ Y k {k<j})
          (t : F.ob (Dᵇ Y k {k<j}))
          → subst Wᵇ p (pairᵇ k (subst (λ (X : Set ℓV) → F.ob X) (≡.sym e) t))
          ≡ pairᵇ k t
        pair-transport j {j<i} k {k<j} ≡.refl e t =
          ≡.trans
            (subst-refl (pairᵇ k (subst (λ (X : Set ℓV) → F.ob X) (≡.sym e) t)))
            (≡.cong (pairᵇ k)
              (≡.trans
                (subst-irrel (≡.sym e) ≡.refl t)
                (subst-refl t)))

        bridge : ∀ᵇ i λ j {j<i}
          → ∀ᵇ j λ k {k<j}
          → (t : F.ob (Dᵇ A' k {<ᵇ<ᵇ j<i k<j}))
          → subst (λ (X : Set ℓV) → X)
              (≡.funExtip⁻ (≡.funExt⁻ domain-family-eq j) j<i)
              ((τᵇ A) j k
                (subst (λ (X : Set ℓV) → F.ob X)
                  (≡.sym
                    (≡.funExtip⁻
                      (≡.funExt⁻ domain-family-eq k)
                      (<ᵇ<ᵇ j<i k<j)))
                  t))
            ≡ τᵇ A' j k t
        bridge j {j<i} k {k<j} t =
          let
            p = δ .stage j {j<i} .unbox
            p' = δ' .stage j {j<i} .unbox
            rj = restriction-eq j {j<i}
            e-j = ≡.funExtip⁻ (≡.funExt⁻ domain-family-eq j) j<i
            e-k = ≡.funExtip⁻
              (≡.funExt⁻ domain-family-eq k)
              (<ᵇ<ᵇ j<i k<j)
            tA = subst (λ (X : Set ℓV) → F.ob X) (≡.sym e-k) t
            τA = τᵇ A
            τA' = τᵇ A'
          in (subst (λ (X : Set ℓV) → X) e-j (τA j k tA)
            ≡⟨ subst-irrel e-j (domain-eq j {j<i}) (τA j k tA) ⟩
          subst (λ (X : Set ℓV) → X) (domain-eq j {j<i}) (τA j k tA)
            ≡⟨ subst-irrel
                  (domain-eq j {j<i})
                  (≡.trans p (≡.trans (≡.cong ◇ rj) (≡.sym p')))
                  (τA j k tA) ⟩
          subst (λ (X : Set ℓV) → X)
            (≡.trans p (≡.trans (≡.cong ◇ rj) (≡.sym p')))
            (τA j k tA)
            ≡⟨ ≡.sym
                 (subst-subst (λ (X : Set ℓV) → X) p
                   (≡.trans (≡.cong ◇ rj) (≡.sym p'))
                   (τA j k tA)) ⟩
          subst (λ (X : Set ℓV) → X)
            (≡.trans (≡.cong ◇ rj) (≡.sym p'))
            (subst (λ (X : Set ℓV) → X) p (τA j k tA))
            ≡⟨ ≡.cong
                 (subst (λ (X : Set ℓV) → X)
                   (≡.trans (≡.cong ◇ rj) (≡.sym p')))
                 (δ .beta j k tA) ⟩
          subst (λ (X : Set ℓV) → X)
            (≡.trans (≡.cong ◇ rj) (≡.sym p'))
            Q.[ pairᵇ k tA ]
            ≡⟨ ≡.sym
                 (subst-subst (λ (X : Set ℓV) → X) (≡.cong ◇ rj) (≡.sym p')
                   Q.[ pairᵇ k tA ]) ⟩
          subst (λ (X : Set ℓV) → X) (≡.sym p')
            (subst (λ (X : Set ℓV) → X) (≡.cong ◇ rj) Q.[ pairᵇ k tA ])
            ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p'))
                 (≡.sym (subst-cong (λ (X : Set ℓV) → X) ◇ rj
                   Q.[ pairᵇ k tA ])) ⟩
          subst (λ (X : Set ℓV) → X) (≡.sym p')
            (subst (λ X → ◇ X) rj Q.[ pairᵇ k tA ])
            ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p'))
                 (quotient-transport rj (pairᵇ k tA)) ⟩
          subst (λ (X : Set ℓV) → X) (≡.sym p')
            Q.[ subst Wᵇ rj (pairᵇ k tA) ]
            ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p'))
                 (≡.cong Q.[_] (pair-transport j {j<i} k {k<j} rj e-k t)) ⟩
          subst (λ (X : Set ℓV) → X) (≡.sym p') Q.[ pairᵇ k t ]
            ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p'))
                 (≡.sym (δ' .beta j k t)) ⟩
          subst (λ (X : Set ℓV) → X) (≡.sym p')
            (subst (λ (X : Set ℓV) → X) p' (τA' j k t))
            ≡⟨ subst-inv (λ (X : Set ℓV) → X) p' ⟩
          τA' j k t ∎)

-- Contractibility packages existence and uniqueness so that the
-- proposition-only well-founded recursor can define a Set-valued family.
FixSizeStructᵇ-contractible : ∀ i → isContr (FixSizeStructᵇ i)
FixSizeStructᵇ-contractible = wf-rec Z._<_ Z.iswf< C hyp
  where
  C : Size → Prop _
  C i = isContr (FixSizeStructᵇ i)

  hyp : ∀ i → (∀ j → j <ᵇ i → C j) → C i
  hyp i ih = ∃i candidate , λ I → FixSizeStructᵇ-uniq i candidate I
    where
    -- Choose the recursively constructed fixed point at every predecessor.
    prev : Πᵇ i λ j {j<i} → FixSizeStructᵇ j
    prev j {j<i} = A!C.a!c a!c* (FixSizeStructᵇ j) (ih j j<i)

    domi : Dᵇ-type i
    domi j {j<i} = ◇ ((prev j {j<i}) .proj₁)

    -- Every earlier domain can be identified with the corresponding domain
    -- in the fixed point chosen at the current predecessor.
    domi< : ∀ j {j<i} k {k<j}
      → domi k {<ᵇ<ᵇ j<i k<j}
        ≡ Dᵇ ((prev j {j<i}) .proj₁) k {k<j}
    domi< j {j<i} k {k<j} =
      ≡.trans
        (≡.cong ◇
          (≡.cong proj₁
            (FixSizeStructᵇ-uniq k
              (prev k {<ᵇ<ᵇ j<i k<j})
              (FixSizeStructᵇ↓ᵇ (prev j {j<i}) k {k<j}))))
        (≡.sym (p .unbox))
      where
      p = (prev j {j<i}) .proj₂ .stage k {k<j}

    pair-transport : ∀ (j : Size) (k : Size) {k<j}
      {X Y : IdxStructᵇ j}
      (p : X ≡ Y)
      (e : Dᵇ X k {k<j} ≡ Dᵇ Y k {k<j})
      (t : F.ob (Dᵇ Y k {k<j}))
      → subst Wᵇ p (pairᵇ k (subst (λ (X : Set ℓV) → F.ob X) (≡.sym e) t))
      ≡ pairᵇ k t
    pair-transport j k {k<j} ≡.refl e t =
      ≡.trans
        (subst-refl (pairᵇ k (subst (λ (X : Set ℓV) → F.ob X) (≡.sym e) t)))
        (≡.cong (pairᵇ k)
          (≡.trans
            (subst-irrel (≡.sym e) ≡.refl t)
            (subst-refl t)))

    pair-transportʰ : ∀ (j k : Size) {k<j : k <ᵇ j} {X Y : IdxStructᵇ j}
      (p : X ≡ Y)
      (a : F.ob (Dᵇ X k {k<j}))
      (b : F.ob (Dᵇ Y k {k<j}))
      → a ≡ʰ b
      → transport (≡.cong Wᵇ p) (pairᵇ {α = j} k {k<j} a)
        ≡ pairᵇ {α = j} k {k<j} b
    pair-transportʰ j k {k<j} {X = X} {Y = Y} ≡.refl a b (mk≡ʰ q r) =
      ≡.cong (λ (z : F.ob (Dᵇ X k {k<j})) →
        pairᵇ {α = j} k {k<j} z)
        (≡.trans
          (≡.sym
            (≡.trans
              (subst-irrel {B = λ X → X} q ≡.refl a)
              (subst-refl a)))
          r)

    τi : τᵇ-type i domi
    τi j {j<i} k {k<j} t =
      Q.[ pairᵇ k {k<j}
        (subst (λ X → F.ob X)
          (domi< j {j<i} k {k<j}) t) ]

    Di : IdxStructᵇ i
    Di = mkIdxStructᵇ domi τi

    Di↓ᵇ : ∀ j {j<i} → (Di ↓ᵇ j) {j<i} ≡ (prev j {j<i}) .proj₁
    Di↓ᵇ j {j<i} =
      IdxStructᵇ-ext domain-family-eq tau-family-eq
      where
      domain-family-eq :
        Dᵇ ((Di ↓ᵇ j) {j<i}) ≡ Dᵇ ((prev j {j<i}) .proj₁)
      domain-family-eq =
        funExt λ k → funExtip λ p → domi< j {j<i} k {k<j = p}

      tau-family-eq :
        subst
          (λ X → τᵇ-type j X)
          domain-family-eq
          (τᵇ ((Di ↓ᵇ j) {j<i}))
          ≡ τᵇ ((prev j {j<i}) .proj₁)
      tau-family-eq =
        funExt λ k →
        funExtip λ k<j →
        funExt λ l →
        funExtip λ l<k →
        funExt λ t →
        r k {k<j} l {l<k} t
        where
        r : ∀ᵇ j λ k {k<j}
          → ∀ᵇ k λ l {l<k}
          → (t : F.ob (Dᵇ ((prev j {j<i}) .proj₁) l {<ᵇ<ᵇ k<j l<k}))
          → subst (τᵇ-type j) domain-family-eq
              (τᵇ ((Di ↓ᵇ j) {j<i})) k l t
            ≡ τᵇ ((prev j {j<i}) .proj₁) k l t
        r k {k<j} l {l<k} t =
          subst (τᵇ-type j) domain-family-eq
            (τᵇ ((Di ↓ᵇ j) {j<i})) k {k<j} l {l<k} t
            ≡⟨ transport-τ domain-family-eq
                 (τᵇ ((Di ↓ᵇ j) {j<i})) k {k<j} l {l<k} t ⟩
          subst (λ (X : Set ℓV) → X)
            (≡.funExtip⁻ (≡.funExt⁻ domain-family-eq k) k<j)
            ((τᵇ ((Di ↓ᵇ j) {j<i})) k l
              (subst (λ (X : Set ℓV) → F.ob X)
                (≡.sym
                  (≡.funExtip⁻
                    (≡.funExt⁻ domain-family-eq l)
                    (<ᵇ<ᵇ k<j l<k)))
                t))
            ≡⟨ bridge k {k<j} l {l<k} t ⟩
          τᵇ ((prev j {j<i}) .proj₁) k l t ∎
          where
          open ≡.≡-Reasoning

          transport-τ : ∀ {X Y : Dᵇ-type j}
            (p : X ≡ Y) (f : τᵇ-type j X)
            (k : Size) {k<j} (l : Size) {l<k}
            (t : F.ob (Y l {<ᵇ<ᵇ k<j l<k}))
            → subst (τᵇ-type j) p f k {k<j} l {l<k} t
            ≡ subst (λ (X : Set ℓV) → X)
                (≡.funExtip⁻ (≡.funExt⁻ p k) k<j)
                (f k {k<j} l {l<k}
                  (subst (λ (X : Set ℓV) → F.ob X)
                    (≡.sym
                      (≡.funExtip⁻
                        (≡.funExt⁻ p l)
                        (<ᵇ<ᵇ k<j l<k)))
                    t))
          transport-τ ≡.refl f k l t = ≡.refl

          bridge : ∀ᵇ j λ k {k<j}
            → ∀ᵇ k λ l {l<k}
            → (t : F.ob (Dᵇ ((prev j {j<i}) .proj₁) l
                         {<ᵇ<ᵇ k<j l<k}))
            → subst (λ (X : Set ℓV) → X)
                (≡.funExtip⁻ (≡.funExt⁻ domain-family-eq k) k<j)
                ((τᵇ ((Di ↓ᵇ j) {j<i})) k {k<j} l {l<k}
                  (subst (λ (X : Set ℓV) → F.ob X)
                    (≡.sym
                      (≡.funExtip⁻
                        (≡.funExt⁻ domain-family-eq l)
                        (<ᵇ<ᵇ k<j l<k)))
                    t))
              ≡ τᵇ ((prev j {j<i}) .proj₁) k {k<j} l {l<k} t
          bridge k {k<j} l {l<k} t =
            let
              e-k = ≡.funExtip⁻ (≡.funExt⁻ domain-family-eq k) k<j
              e-l : Dᵇ ((Di ↓ᵇ j) {j<i}) l {<ᵇ<ᵇ k<j l<k}
                    ≡ Dᵇ ((prev j {j<i}) .proj₁) l {<ᵇ<ᵇ k<j l<k}
              e-l = ≡.funExtip⁻
                (≡.funExt⁻ domain-family-eq l)
                (<ᵇ<ᵇ k<j l<k)
              h : domi l {<ᵇ<ᵇ j<i (<ᵇ<ᵇ k<j l<k)}
                    ≡ Dᵇ ((prev k {<ᵇ<ᵇ j<i k<j}) .proj₁) l {l<k}
              h = domi< k {<ᵇ<ᵇ j<i k<j} l {l<k}
              p = (prev j {j<i}) .proj₂ .stage k {k<j} .unbox
              qk = FixSizeStructᵇ-uniq k
                (prev k {<ᵇ<ᵇ j<i k<j})
                (FixSizeStructᵇ↓ᵇ (prev j {j<i}) k {k<j})
              qk₀ : (prev k {<ᵇ<ᵇ j<i k<j}) .proj₁
                  ≡ (FixSizeStructᵇ↓ᵇ (prev j {j<i}) k {k<j}) .proj₁
              qk₀ = ≡.cong (λ (z : FixSizeStructᵇ k) → z .proj₁) qk
              e-input = ≡.cong (λ X → Dᵇ X l {l<k}) qk₀
              t₀ : F.ob (domi l {<ᵇ<ᵇ j<i (<ᵇ<ᵇ k<j l<k)})
              t₀ = subst (λ (X : Set ℓV) → F.ob X) (≡.sym e-l) t
              t₁ : F.ob (Dᵇ ((prev k {<ᵇ<ᵇ j<i k<j}) .proj₁) l {l<k})
              t₁ = subst (λ (X : Set ℓV) → F.ob X) h t₀
              u : Wᵇ ((prev k {<ᵇ<ᵇ j<i k<j}) .proj₁)
              u = pairᵇ l {l<k}
                t₁
              t-h : t₁ ≡ʰ t
              t-h = transʰ
                (subst≡ʰ (λ X → F.ob X) h t₀)
                (subst≡ʰ (λ X → F.ob X) (≡.sym e-l) t)
              pair-h : transport (≡.cong Wᵇ qk₀)
                  (pairᵇ {α = k} l {l<k} t₁)
                ≡ pairᵇ {α = k} l {l<k} t
              pair-h = pair-transportʰ k l {l<k} qk₀ t₁ t t-h
              qtrans : subst (λ (X : IdxStructᵇ k) → ◇ X) qk₀ Q.[ u ]
                ≡ Q.[ subst Wᵇ qk₀ u ]
              qtrans = quotient-transport qk₀ u
            in
            subst (λ (X : Set ℓV) → X) e-k
              (τᵇ ((Di ↓ᵇ j) {j<i}) k l t₀)
              ≡⟨ subst-irrel e-k (domi< j {j<i} k {k<j}) _ ⟩
             subst (λ (X : Set ℓV) → X)
               (domi< j {j<i} k {k<j})
               Q.[ u ]
              ≡⟨ subst-irrel
                   (domi< j {j<i} k {k<j})
                    (≡.trans (≡.cong ◇ qk₀) (≡.sym p))
                    Q.[ u ] ⟩
            subst (λ (X : Set ℓV) → X)
              (≡.trans (≡.cong ◇ qk₀) (≡.sym p))
              Q.[ u ]
              ≡⟨ ≡.sym
                   (subst-subst (λ (X : Set ℓV) → X)
                      (≡.cong ◇ qk₀) (≡.sym p)
                      Q.[ u ]) ⟩
            subst (λ (X : Set ℓV) → X) (≡.sym p)
              (subst (λ (X : Set ℓV) → X)
                (≡.cong ◇ qk₀)
                Q.[ u ])
              ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p))
                   (≡.sym
                     (subst-cong (λ (X : Set ℓV) → X) ◇
                        qk₀
                        Q.[ u ])) ⟩
            subst (λ (X : Set ℓV) → X) (≡.sym p)
              (subst (λ (X : IdxStructᵇ k) → ◇ X) qk₀
                Q.[ u ])
              ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p))
                     qtrans ⟩
             subst (λ (X : Set ℓV) → X) (≡.sym p)
               Q.[ subst Wᵇ qk₀ u ]
                 ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p))
                      (≡.cong Q.[_]
                        (subst-cong (λ (X : Set ℓV) → X) Wᵇ qk₀ u)) ⟩
               subst (λ (X : Set ℓV) → X) (≡.sym p)
                 Q.[ subst (λ v → v) (≡.cong Wᵇ qk₀) u ]
                 ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p))
                     (≡.cong Q.[_] pair-h) ⟩
               subst (λ (X : Set ℓV) → X) (≡.sym p)
                Q.[ pairᵇ l {l<k} t ]
              ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p))
                   (≡.sym ((prev j {j<i}) .proj₂ .beta k l t)) ⟩
            subst (λ (X : Set ℓV) → X) (≡.sym p)
              (subst (λ (X : Set ℓV) → X) p
                (τᵇ ((prev j {j<i}) .proj₁) k l t))
              ≡⟨ subst-inv (λ (X : Set ℓV) → X) p ⟩
            τᵇ ((prev j {j<i}) .proj₁) k l t ∎

    δi : isFixSizeStructᵇ Di
    δi = record
      { stage = λ j {j<i} →
          box (≡.cong ◇ (≡.sym (Di↓ᵇ j {j<i})))
      ; beta = beta-i }
      where
      open ≡.≡-Reasoning

      beta-i : ∀ j {j<i} k {k<j} (t : F.ob (Dᵇ Di k {<ᵇ<ᵇ j<i k<j}))
        → subst (λ (X : Set ℓV) → X)
            (≡.cong ◇ (≡.sym (Di↓ᵇ j {j<i})))
            (τᵇ Di j {j<i} k {k<j} t)
          ≡ Q.[ pairᵇ k {k<j} t ]
      beta-i j {j<i} k {k<j} t =
        subst (λ (X : Set ℓV) → X)
          (≡.cong ◇ (≡.sym (Di↓ᵇ j {j<i})))
          (τᵇ Di j {j<i} k {k<j} t)
          ≡⟨ subst-irrel
               (≡.cong ◇ (≡.sym (Di↓ᵇ j {j<i})))
               (≡.cong ◇ (≡.sym (Di↓ᵇ j {j<i})))
               (τᵇ Di j {j<i} k {k<j} t) ⟩
        subst (λ (X : Set ℓV) → X)
          (≡.cong ◇ (≡.sym (Di↓ᵇ j {j<i})))
          Q.[ pairᵇ k {k<j}
            (subst (λ (X : Set ℓV) → F.ob X)
              (domi< j {j<i} k {k<j}) t) ]
          ≡⟨ ≡.sym (subst-cong (λ (X : Set ℓV) → X) ◇
               (≡.sym (Di↓ᵇ j {j<i})) _ ) ⟩
        subst (λ (X : IdxStructᵇ j) → ◇ X)
          (≡.sym (Di↓ᵇ j {j<i}))
          Q.[ pairᵇ k {k<j}
            (subst (λ (X : Set ℓV) → F.ob X)
              (domi< j {j<i} k {k<j}) t) ]
          ≡⟨ quotient-transport (≡.sym (Di↓ᵇ j {j<i})) _ ⟩
        Q.[ subst Wᵇ (≡.sym (Di↓ᵇ j {j<i}))
          (pairᵇ k {k<j}
            (subst (λ (X : Set ℓV) → F.ob X)
              (domi< j {j<i} k {k<j}) t)) ]
          ≡⟨ ≡.cong Q.[_]
               (pair-transport j k {k<j}
                 (≡.sym (Di↓ᵇ j {j<i}))
                 (≡.sym (domi< j {j<i} k {k<j})) t) ⟩
        Q.[ pairᵇ k {k<j} t ] ∎

    -- Construct the quotient stage from the canonical fixed points below i.
    candidate : FixSizeStructᵇ i
    candidate = Di , δi

-- The bounded recursive family of fixed stages.
initᵇ : ∀ i → FixSizeStructᵇ i
initᵇ i = A!C.a!c a!c* (FixSizeStructᵇ i) (FixSizeStructᵇ-contractible i)

eqIso : ∀ {X Y : Set _} → X ≡ Y → X ≅ˢ Y
eqIso {X} p = ≡.J (λ Y _ → X ≅ˢ Y) p ≅ˢ.refl

-- The global fixed point is assembled from the bounded family.  Q< aligns
-- the canonical quotient at a lower size with the corresponding domain in
-- the larger bounded fixed point.
Q : Size → Set _
Q i = ◇ ((initᵇ i) .proj₁)

Q< : ∀ i → Πᵇ i λ j {j<i} →
  Box (Q j ≡ Dᵇ ((initᵇ i) .proj₁) j {j<i})
Q< i j {j<i} = box
  (≡.trans
    (≡.cong ◇
      (≡.cong proj₁
        (FixSizeStructᵇ-uniq j
          (initᵇ j)
          (FixSizeStructᵇ↓ᵇ (initᵇ i) j {j<i}))))
     (≡.sym ((initᵇ i) .proj₂ .stage j {j<i} .unbox)))

pair-transport-global : ∀ (j : Size) (k : Size) {k<j : k <ᵇ j} {X Y : IdxStructᵇ j}
  (p : X ≡ Y)
  (a : F.ob (Dᵇ X k {k<j}))
  (b : F.ob (Dᵇ Y k {k<j}))
  → a ≡ʰ b
  → transport (≡.cong Wᵇ p) (pairᵇ {α = j} k {k<j} a)
    ≡ pairᵇ {α = j} k {k<j} b
pair-transport-global j k {k<j} {X = X} {Y = Y} ≡.refl a b (mk≡ʰ q r) =
  ≡.cong (λ (z : F.ob (Dᵇ X k {k<j})) → pairᵇ {α = j} k {k<j} z)
    (≡.trans
      (≡.sym
        (≡.trans
          (subst-irrel {B = λ X → X} q ≡.refl a)
          (subst-refl a)))
      r)

eqIso-to : ∀ {X Y : Set _} (p : X ≡ Y) (x : X)
  → eqIso p .≅ˢ.to x ≡ transport p x
eqIso-to ≡.refl x = ≡.refl

initD : IdxStruct
initD = record
  { D = Q
  ; τ = λ i j {j<i} t →
      Q.[ pairᵇ j {j<i}
        (subst (λ X → F.ob X) (Q< i j {j<i} .unbox) t) ] }

D↓ : ∀ i → (initD ↓ i) ≡ (initᵇ i) .proj₁
D↓ i = IdxStructᵇ-ext domain-family-eq tau-family-eq
  where
  domain-family-eq :
    Dᵇ (initD ↓ i) ≡ Dᵇ ((initᵇ i) .proj₁)
  domain-family-eq =
    funExt λ j → funExtip λ p → Q< i j {β<α = p} .unbox

  tau-family-eq :
    subst
      (λ X → τᵇ-type i X)
      domain-family-eq
      (τᵇ (initD ↓ i))
      ≡ τᵇ ((initᵇ i) .proj₁)
  tau-family-eq =
    funExt λ j →
    funExtip λ j<i →
    funExt λ k →
    funExtip λ k<j →
    funExt λ t →
    r j {j<i} k {k<j} t
    where
    r : ∀ᵇ i λ j {j<i}
      → ∀ᵇ j λ k {k<j}
      → (t : F.ob (Dᵇ ((initᵇ i) .proj₁) k {<ᵇ<ᵇ j<i k<j}))
      → subst (τᵇ-type i) domain-family-eq
          (τᵇ (initD ↓ i)) j k t
        ≡ τᵇ ((initᵇ i) .proj₁) j k t
    r j {j<i} k {k<j} t =
      subst (τᵇ-type i) domain-family-eq
        (τᵇ (initD ↓ i)) j {j<i} k {k<j} t
        ≡⟨ transport-τ domain-family-eq (τᵇ (initD ↓ i))
             j {j<i} k {k<j} t ⟩
      subst (λ (X : Set ℓV) → X)
        (≡.funExtip⁻ (≡.funExt⁻ domain-family-eq j) j<i)
        ((τᵇ (initD ↓ i)) j {j<i} k {k<j}
          (subst (λ (X : Set ℓV) → F.ob X)
            (≡.sym
              (≡.funExtip⁻ (≡.funExt⁻ domain-family-eq k)
                (<ᵇ<ᵇ j<i k<j))) t))
        ≡⟨ bridge j {j<i} k {k<j} t ⟩
      τᵇ ((initᵇ i) .proj₁) j {j<i} k {k<j} t ∎
      where
      open ≡.≡-Reasoning
      transport-τ : ∀ {X Y : Dᵇ-type i}
        (p : X ≡ Y) (f : τᵇ-type i X)
        (j : Size) {j<i} (k : Size) {k<j}
        (t : F.ob (Y k {<ᵇ<ᵇ j<i k<j}))
        → subst (τᵇ-type i) p f j {j<i} k {k<j} t
        ≡ subst (λ (X : Set ℓV) → X)
            (≡.funExtip⁻ (≡.funExt⁻ p j) j<i)
            (f j {j<i} k {k<j}
              (subst (λ (X : Set ℓV) → F.ob X)
                (≡.sym
                  (≡.funExtip⁻ (≡.funExt⁻ p k)
                    (<ᵇ<ᵇ j<i k<j))) t))
      transport-τ ≡.refl f j k t = ≡.refl

      bridge : ∀ᵇ i λ j {j<i} → ∀ᵇ j λ k {k<j}
        → (t : F.ob (Dᵇ ((initᵇ i) .proj₁) k {<ᵇ<ᵇ j<i k<j}))
        → subst (λ (X : Set ℓV) → X)
            (≡.funExtip⁻ (≡.funExt⁻ domain-family-eq j) j<i)
            ((τᵇ (initD ↓ i)) j {j<i} k {k<j}
              (subst (λ (X : Set ℓV) → F.ob X)
                (≡.sym
                  (≡.funExtip⁻ (≡.funExt⁻ domain-family-eq k)
                    (<ᵇ<ᵇ j<i k<j))) t))
          ≡ τᵇ ((initᵇ i) .proj₁) j {j<i} k {k<j} t
      bridge j {j<i} k {k<j} t =
        let
          e-j = Q< i j {j<i} .unbox
          e-k = Q< i k {<ᵇ<ᵇ j<i k<j} .unbox
          q = FixSizeStructᵇ-uniq j
            (initᵇ j)
            (FixSizeStructᵇ↓ᵇ (initᵇ i) j {j<i})
          q₀ = ≡.cong (λ (z : FixSizeStructᵇ j) → z .proj₁) q
          p = (initᵇ i) .proj₂ .stage j {j<i} .unbox
          t₀ = subst (λ (X : Set ℓV) → F.ob X) (≡.sym e-k) t
          t₁ = subst (λ (X : Set ℓV) → F.ob X)
            (Q< j k {k<j} .unbox) t₀
          t-h = transʰ
            (subst≡ʰ (λ X → F.ob X) (Q< j k {k<j} .unbox) t₀)
            (subst≡ʰ (λ X → F.ob X) (≡.sym e-k) t)
          u : Wᵇ ((initᵇ j) .proj₁)
          u = pairᵇ k {k<j} t₁
          pair-h = pair-transport-global j k {k<j} q₀ t₁ t t-h
        in
        subst (λ (X : Set ℓV) → X) e-j
          ((τᵇ (initD ↓ i)) j {j<i} k {k<j} t₀)
          ≡⟨ subst-irrel e-j
               (≡.trans (≡.cong ◇ q₀) (≡.sym p)) _ ⟩
        subst (λ (X : Set ℓV) → X)
          (≡.trans (≡.cong ◇ q₀) (≡.sym p))
          Q.[ u ]
          ≡⟨ ≡.sym
               (subst-subst (λ (X : Set ℓV) → X)
                 (≡.cong ◇ q₀) (≡.sym p) Q.[ u ]) ⟩
        subst (λ (X : Set ℓV) → X) (≡.sym p)
          (subst (λ (X : Set ℓV) → X) (≡.cong ◇ q₀) Q.[ u ])
          ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p))
               (≡.sym (subst-cong (λ (X : Set ℓV) → X) ◇ q₀ Q.[ u ])) ⟩
        subst (λ (X : Set ℓV) → X) (≡.sym p)
          (subst (λ (X : IdxStructᵇ j) → ◇ X) q₀ Q.[ u ])
          ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p))
               (quotient-transport q₀ u) ⟩
        subst (λ (X : Set ℓV) → X) (≡.sym p)
          Q.[ subst Wᵇ q₀ u ]
          ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p))
               (≡.cong Q.[_]
                 (subst-cong (λ (X : Set ℓV) → X) Wᵇ q₀ u)) ⟩
        subst (λ (X : Set ℓV) → X) (≡.sym p)
          Q.[ transport (≡.cong Wᵇ q₀) u ]
          ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p))
               (≡.cong Q.[_] pair-h) ⟩
        subst (λ (X : Set ℓV) → X) (≡.sym p)
          Q.[ pairᵇ k {k<j} t ]
          ≡⟨ ≡.cong (subst (λ (X : Set ℓV) → X) (≡.sym p))
               (≡.sym ((initᵇ i) .proj₂ .beta j k t)) ⟩
        subst (λ (X : Set ℓV) → X) (≡.sym p)
          (subst (λ (X : Set ℓV) → X) p
            (τᵇ ((initᵇ i) .proj₁) j {j<i} k {k<j} t))
          ≡⟨ subst-inv (λ (X : Set ℓV) → X) p ⟩
        τᵇ ((initᵇ i) .proj₁) j {j<i} k {k<j} t ∎

δ : FixedPoint initD
δ = record
  { stage = λ i →
      eqIso (≡.cong ◇ (≡.sym (D↓ i)))
  ; τ-β = tau-beta }
  where
  open ≡.≡-Reasoning

  tau-beta : ∀ i j {j<i} (t : F.ob (D initD j))
    → eqIso (≡.cong ◇ (≡.sym (D↓ i))) .≅ˢ.to
        (τ initD i j {j<i} t)
      ≡ Q.[ pairᵇ j {j<i} t ]
  tau-beta i j {j<i} t =
    eqIso (≡.cong ◇ (≡.sym (D↓ i))) .≅ˢ.to
      (τ initD i j {j<i} t)
      ≡⟨ eqIso-to (≡.cong ◇ (≡.sym (D↓ i)))
           (τ initD i j {j<i} t) ⟩
    transport (≡.cong ◇ (≡.sym (D↓ i)))
      Q.[ pairᵇ j {j<i}
        (subst (λ X → F.ob X) (Q< i j {j<i} .unbox) t) ]
      ≡⟨ ≡.sym
           (subst-cong (λ X → X) ◇ (≡.sym (D↓ i))
             Q.[ pairᵇ j {j<i}
               (subst (λ X → F.ob X) (Q< i j {j<i} .unbox) t) ]) ⟩
    subst (λ X → ◇ X) (≡.sym (D↓ i))
      Q.[ pairᵇ j {j<i}
        (subst (λ X → F.ob X) (Q< i j {j<i} .unbox) t) ]
      ≡⟨ quotient-transport (≡.sym (D↓ i)) _ ⟩
     Q.[ subst Wᵇ (≡.sym (D↓ i))
       (pairᵇ j {j<i}
         (subst (λ X → F.ob X) (Q< i j {j<i} .unbox) t)) ]
      ≡⟨ ≡.cong Q.[_]
           (subst-cong (λ X → X) Wᵇ (≡.sym (D↓ i))
             (pairᵇ j {j<i}
               (subst (λ X → F.ob X) (Q< i j {j<i} .unbox) t))) ⟩
    Q.[ transport (≡.cong Wᵇ (≡.sym (D↓ i)))
      (pairᵇ j {j<i}
        (subst (λ X → F.ob X) (Q< i j {j<i} .unbox) t)) ]
      ≡⟨ ≡.cong Q.[_]
           (pair-transport-global i j {j<i}
             (≡.sym (D↓ i))
             (subst (λ X → F.ob X) (Q< i j {j<i} .unbox) t)
             t
             (subst≡ʰ (λ X → F.ob X) (Q< i j {j<i} .unbox) t)) ⟩
    Q.[ pairᵇ j {j<i} t ] ∎

init : FixSizeStruct
init = initD , δ
