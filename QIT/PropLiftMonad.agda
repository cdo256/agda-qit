open import QIT.Prelude
open import QIT.Prop
open import QIT.Function.Base
open import QIT.Set.Bijection 

module QIT.PropLiftMonad
  ⦃ pathElim* : PathElim ⦄
  ⦃ propExt* : PropExt ⦄
  ⦃ funExt* : FunExt ⦄
  where

open PropExt propExt*
open FunExt funExt*

record PropLift ℓP (X : Set ℓX) : Set (lsuc ℓP ⊔ ℓX) where
  constructor _⊢_
  field
    Cond : Prop ℓP
    val : Cond → X

open PropLift public

module _ {ℓP} where
  infixl 7 _!_
  infixl 8 _↓
  return : {X : Set ℓX} → X → PropLift ℓP X
  return x = ⊤* ⊢ λ _ → x
  fail : {X : Set ℓX} → PropLift ℓP X
  fail = ⊥* ⊢ λ ()
  assume : {X : Set ℓX} → (P : Prop ℓP) → (P → PropLift ℓP X) → PropLift ℓP X
  assume P x* = (P ∧ᵖ (λ p → x* p .Cond)) ⊢ λ (∧i p , q) → x* p .val q
  _>>=_ : {X : Set ℓX} {Y : Set ℓY} → PropLift ℓP X → (X → PropLift ℓP Y) → PropLift ℓP Y
  (P ⊢ x) >>= f = (P ∧ᵖ λ p → f (x p) .Cond) ⊢ λ (∧i p , q) → f (x p) .val q
  _>>_ : {X : Set ℓX} {Y : Set ℓY} → PropLift ℓP X → PropLift ℓP Y → PropLift ℓP Y
  x* >> y* = x* >>= λ _ → y*
  _<*>_ : {X : Set ℓX} {Y : Set ℓY} → PropLift ℓP (X → Y) → PropLift ℓP X → PropLift ℓP Y
  _<*>_ (P ⊢ f) (Q ⊢ x) = (P ⊢ f) >>= λ f → Q ⊢ λ q → f (x q)
  map : {X : Set ℓX} {Y : Set ℓY} → (X → Y) → PropLift ℓP X → PropLift ℓP Y
  map f x* = return f <*> x*

  _↓ : ∀ {X : Set ℓX} → PropLift ℓP X → Prop ℓP
  (P ⊢ _) ↓ = P

  _↑ : ∀ {X : Set ℓX} → PropLift ℓP X → Prop ℓP
  (P ⊢ _) ↑ = ¬ P

  _!_ : ∀ {X : Set ℓX} → (x* : PropLift ℓP X) → x* ↓ → X
  (P ⊢ x) ! p = x p

  merge : {X : Set ℓX} {Y : Set ℓY} → (Y → PropLift ℓP X) → PropLift (ℓP ⊔ ℓY) (Y → X)
  merge {X = X} {Y} x* = (∀ y → x* y ↓) ⊢ λ p y → x* y ! p y

  _≈_ : ∀ {ℓA} {X : Set ℓA} → PropLift ℓP X → PropLift ℓP X → Prop _
  (P ⊢ f) ≈ (Q ⊢ g) =
    (P ⇔ Q) ∧ ∀ p q → f p ≡ g q

  PropLift≡ : {X : Set ℓX} {x* y* : PropLift ℓP X}
    → (p : x* ↓ ≡ y* ↓)
    → (q : subst (_↝ X) p (x* !_) ≡ (y* !_))
    → x* ≡ y*
  PropLift≡ p q = ≡.dcong₂ _⊢_ p q

  ≈→≡ : ∀ {ℓA} {X : Set ℓA} → {x* y* : PropLift ℓP X} → x* ≈ y* → x* ≡ y*
  ≈→≡ {X = X} {P ⊢ f} {Q ⊢ g} (∧i p⇔q , f≡g) = PropLift≡ (propExt p⇔q) (r (propExt p⇔q))
    where
    r : (pq : P ≡ Q) → ≡.subst (λ ○ → ○ → X) pq f ≡ g
    r ≡.refl = funExtp λ p → f≡g p p

  mk≡ : ∀ {ℓA} {X : Set ℓA} → {x* y* : PropLift ℓP X}
       → (x* ↓ → y* ↓) → (y* ↓ → x* ↓) → (∀ x↓ y↓ → x* ! x↓ ≡ y* ! y↓)
       → x* ≡ y*
  mk≡ x↓→y↓ y↓→x↓ x!≡y! = ≈→≡ (∧i ∧i x↓→y↓ , y↓→x↓ , x!≡y!)

  mk≡↓ : ∀ {ℓA} {X : Set ℓA} → {x* y* : PropLift ℓP X}
       → (x↓ : x* ↓) → (y↓ : y* ↓) → x* ! x↓ ≡ y* ! y↓
       → x* ≡ y*
  mk≡↓ x↓ y↓ p = ≈→≡ (∧i (∧i (λ _ → y↓) , (λ _ → x↓)) , λ _ _ → p)

  mk≡↑ : ∀ {ℓA} {X : Set ℓA} → {x* y* : PropLift ℓP X}
       → (x↑ : x* ↑) → (y↑ : y* ↑)
       → x* ≡ y*
  mk≡↑ x↑ y↑ = ≈→≡ (∧i (∧i (λ x↓ → ⊥e (x↑ x↓)) , (λ y↓ → ⊥e (y↑ y↓))) , λ x↓ y↓ → ⊥e (x↑ x↓))

  ≈refl : ∀ {ℓA} {X : Set ℓA} → (x* : PropLift ℓP X) → x* ≈ x*
  ≈refl (P ⊢ f) = ∧i ∧i (λ z → z) , (λ z → z) , λ _ _ → ≡.refl

  ≡→≈ : ∀ {ℓA} {X : Set ℓA} → {x* y* : PropLift ℓP X} → x* ≡ y* → x* ≈ y*
  ≡→≈ {x* = x*} {y*} p = substp (x* ≈_) p (≈refl x*)

  ≡! : ∀ {ℓA} {X : Set ℓA}
    → {x* y* : PropLift ℓP X}
    → x* ≡ y*
    → {x↓ : x* ↓}
    → {y↓ : y* ↓}
    → x* ! x↓ ≡ y* ! y↓
  ≡! x = dcongsp _!_ x

  transp↓ : {X : Set ℓA} → {x* y* : PropLift ℓP X} → x* ≡ y*
    → (qx : x* ↓) → y* ↓
  transp↓ ≡.refl qx = qx

  transp↓⁻ : {X : Set ℓA} → {x* y* : PropLift ℓP X} → x* ≡ y*
    → (qy : y* ↓) → x* ↓
  transp↓⁻ ≡.refl qy = qy

  subst↓ : ∀ {A : Set ℓA} {B : Set ℓB} (C : PropLift ℓP A → PropLift ℓP B)
    → {a₁ a₂ : PropLift ℓP A}
    → a₁ ≡ a₂ → C a₁ ↓ → C a₂ ↓
  subst↓ C ≡.refl x = x

  subst↓₂ : ∀ {A : Set ℓA} {B : Set ℓB} {C : Set ℓC} 
    → (D : PropLift ℓP A → PropLift ℓP B → PropLift ℓP C)
    → {a₁ a₂ : PropLift ℓP A}
    → {b₁ b₂ : PropLift ℓP B}
    → a₁ ≡ a₂ → b₁ ≡ b₂
    → D a₁ b₁ ↓ → D a₂ b₂ ↓
  subst↓₂ C ≡.refl ≡.refl x = x
  
  subst↓₃ : ∀ {A : Set ℓA} {B : Set ℓB} {C : Set ℓC} {D : Set ℓD}
    → (E : PropLift ℓP A → PropLift ℓP B → PropLift ℓP C → PropLift ℓP D)
    → {a₁ a₂ : PropLift ℓP A}
    → {b₁ b₂ : PropLift ℓP B}
    → {c₁ c₂ : PropLift ℓP C}
    → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂
    → E a₁ b₁ c₁ ↓ → E a₂ b₂ c₂ ↓
  subst↓₃ C ≡.refl ≡.refl ≡.refl x = x
  
  transp! : {X : Set ℓA} → {x* y* : PropLift ℓP X} → (p : x* ≡ y*)
    → (x↓ : x* ↓)
    → x* ! x↓ ≡ y* ! (transp↓ p x↓)
  transp! ≡.refl qx = ≡.refl

  transp!⁻ : {X : Set ℓA} → {x* y* : PropLift ℓP X} → (p : x* ≡ y*)
    → (qy : y* ↓)
    → x* ! (transp↓⁻ p qy) ≡ y* ! qy
  transp!⁻ ≡.refl qy = ≡.refl

  transp↓! : {X : Set ℓA} → {x* y* : PropLift ℓP X} → (p : x* ≡ y*)
    → (qx : x* ↓)
    → y* ↓ ∧ᵖ λ qy
    → x* ! qx ≡ y* ! qy
  transp↓! p qx = ∧i transp↓ p qx , transp! p qx

  return-inj : {X : Set ℓX} {x y : X} → return x ≡ return y → x ≡ y
  return-inj {ℓX} {X} {x} {y} p =
    ≡.funExtp⁻ r tt*
    where
    q : Cond (return x) ≡ Cond (return y)
    q = ≡.cong Cond p
    r : ≡.subst (_↝ X) q (val (return x)) ≡ val (return y)
    r = ≡.dcong-∘ (_↝ X) (PropLift ℓP X) Cond val p
    open ≡.≡-Reasoning

  map-inj : {X : Set ℓX} {Y : Set ℓY} → (f : X → Y) → {x* y* : PropLift ℓP X}
    → map f x* ≡ map f y*
    → IsInjection f
    → x* ≡ y*
  map-inj {ℓX} {ℓY} {X} {Y} f {P ⊢ x} {Q ⊢ y} map≡ inj-f =
    ≈→≡ (∧i P⇔Q , r)
    where
    map≈ : map f (P ⊢ x) ≈ map f (Q ⊢ y)
    map≈ = ≡→≈ map≡
    open ≡.≡-Reasoning
    ⊤' = LiftP ℓP ⊤
    p'→q' : ⊤' ∧ P → (⊤' ∧ Q)
    p'→q' = map≈ .∧e₁ .∧e₁
    q'→p' : (⊤' ∧ Q) → (⊤' ∧ P)
    q'→p' = map≈ .∧e₁ .∧e₂
    u : (p : ⊤' ∧ P) (q : ⊤' ∧ Q)
      → f (x (p .∧e₂)) ≡ f (y (q .∧e₂))
    u = map≈ .∧e₂
    p→q : P → Q
    p→q p = p'→q' (∧i tt* , p) .∧e₂ 
    q→p : Q → P
    q→p q = q'→p' (∧i tt* , q) .∧e₂
    P⇔Q : P ⇔ Q
    P⇔Q = ∧i p→q , q→p
    r : (p : P) (q : Q) → x p ≡ y q
    r p q =
      inj-f (u (∧i tt* , p) (∧i tt* , q))

  map-beta : {X : Set ℓX} {Y : Set ℓY}
    → (f : X → Y) → (x : X) 
    → map f (return x) ≡ return (f x) 
  map-beta f x =
    ≈→≡ (∧i (∧i (λ _ → tt*)
            , λ _ → ∧i tt* , tt* )
        , λ _ _ → ≡.refl)

  map-fold : {X : Set ℓX} {Y : Set ℓY} {Z : Set ℓZ}
    → (g : Y → Z) (f : X → Y) → (x* : PropLift ℓP X)
    → map g (map f x*) ≡ map (g ∘ f) x*
  map-fold g f x* = ≈→≡ (∧i ∧i p→q , q→p , λ _ _ → ≡.refl)
    where
    P Q : Prop ℓP
    P = map g (map f x*) .Cond
    Q = map (g ∘ f) x* .Cond
    p→q : P → Q
    p→q (∧i tt* , ∧i tt* , p) = ∧i tt* , p
    q→p : Q → P
    q→p (∧i tt* , p) = ∧i tt* , ∧i tt* , p

  map-return-inj : {X : Set ℓX} {Y : Set ℓY} → (f : X → Y)
    → (x* : PropLift ℓP X) (y : Y)
    → map f x* ≡ return y
    → ΣP X λ x → f x ≡ y
  map-return-inj f (P ⊢ x) y m≡r = x p , u
    where
    m≈r : map f (P ⊢ x) ≈ return y
    m≈r = ≡→≈ m≡r
    p : P
    p = m≈r .∧e₁ .∧e₂ tt* .∧e₂
    u : f (x p) ≡ y
    u = m≈r .∧e₂ (∧i tt* , p) tt*
    
  map≢return : {X : Set ℓX} {Y : Set ℓY} (f : X → Y)
    → (x* : PropLift ℓP X) (y : Y)
    → (∀ x → f x ≢ y)
    → map f x* ≢ return y
  map≢return f x* y fx≢y m≡r =
    let x , u = map-return-inj f x* y m≡r in fx≢y x u

  map≢map : {X : Set ℓX} {Y : Set ℓY} {Z : Set ℓZ}
    → (f : X → Z) (g : Y → Z)
    → (x* : PropLift ℓP X) (y* : PropLift ℓP Y)
    → x* ↓
    → (∀ x y → f x ≢ g y)
    → map f x* ≢ map g y*
  map≢map f g x* y* x↓ fg≢ mfx≡mgy =
    fg≢ (x* ! x↓) (y* ! y↓) (mfx≈mgy .∧e₂ (∧i tt* , x↓) (∧i tt* , y↓))
    where
    mfx≈mgy : map f x* ≈ map g y*
    mfx≈mgy = ≡→≈ mfx≡mgy
    y↓ : y* ↓
    y↓ = mfx≈mgy .∧e₁ .∧e₁ (∧i tt* , x↓) .∧e₂

  assume⁻ : {X : Set ℓX} {y* : PropLift ℓP X}
    → (P : Prop ℓP)
    → (x* : P → PropLift ℓP X)
    → assume P x* ↓
    → P ∧ᵖ λ p → x* p ↓
  assume⁻ P x* assume↓ = assume↓ 

  map⁻ : {X : Set ℓX} {Y : Set ℓY}
    → (f : X → Y) (x* : PropLift ℓP X)
    → map f x* ↓
    → x* ↓
  map⁻ f x* map↓ = map↓ .∧e₂

  >>=⁻ : {X : Set ℓX} {Y : Set ℓY}
    → (x* : PropLift ℓP X) (f* : X → PropLift ℓP Y)
    → (x* >>= f*) ↓
    → x* ↓ ∧ᵖ λ p → f* (x* ! p) ↓
  >>=⁻ f* x* bind↓ = bind↓

  >>⁻ : {X : Set ℓX} {Y : Set ℓY}
    → (x* : PropLift ℓP X) (y* : PropLift ℓP Y)
    → (x* >> y*) ↓
    → x* ↓ ∧ᵖ λ _ → y* ↓
  >>⁻ x* y* bind↓ = bind↓

  <*>⁻ : {X : Set ℓX} {Y : Set ℓY}
    → (f* : PropLift ℓP (X → Y)) (x* : PropLift ℓP X)
    → (f* <*> x*) ↓
    → f* ↓ ∧ᵖ λ _ → x* ↓
  <*>⁻ f* x* app↓ = app↓

  x↓→return : {X : Set ℓX}
    → (x* : PropLift ℓP X)
    → (x↓ : x* ↓)
    → x* ≡ return (x* ! x↓)
  x↓→return x* x↓ = mk≡↓ x↓ tt* ≡.refl

  return→x↓ : {X : Set ℓX} {x : X}
    → (x* : PropLift ℓP X)
    → x* ≡ return x
    → x* ↓
  return→x↓ x* ≡.refl = tt*

  map-bind
    : {X : Set ℓX} {Y : Set ℓY} {Z : Set ℓZ}
    → (g : Y → Z)
    → (x : PropLift ℓP X)
    → (f : X → PropLift ℓP Y)
    → map g (x >>= f)
    ≡ (x >>= λ a → map g (f a))
  map-bind g x f =
    mk≡ l→r r→l λ _ _ → ≡.refl
    where
    l→r : map g (x >>= f) ↓ → (x >>= (λ a → map g (f a))) ↓
    l→r (∧i tt* , ∧i x↓ , fx↓) = ∧i x↓ , ∧i tt* , fx↓
    r→l : (x >>= (λ a → map g (f a))) ↓ → map g (x >>= f) ↓
    r→l (∧i x↓ , ∧i tt* , fx↓) = ∧i tt* , ∧i x↓ , fx↓

  map-assume
    : {X : Set ℓX} {Y : Set ℓY}
    → (g : X → Y)
    → (P : Prop ℓP)
    → (f : P → PropLift ℓP X)
    → map g (assume P f)
    ≡ assume P (λ p → map g (f p))
  map-assume g P f =
    mk≡ l→r r→l λ _ _ → ≡.refl
    where
    l→r : map g (assume P f) ↓ → assume P (λ p → map g (f p)) ↓
    l→r (∧i tt* , ∧i p , fp↓) = ∧i p , ∧i tt* , fp↓
    r→l : assume P (λ p → map g (f p)) ↓ → map g (assume P f) ↓
    r→l (∧i p , ∧i tt* , fp↓) = ∧i tt* , ∧i p , fp↓

map-merge
  : ∀ {ℓP ℓX ℓY ℓZ}
  → {X : Set ℓX} {Y : Set ℓY} {Z : Set ℓZ}
  → (g : X → Z)
  → (x : Y → PropLift ℓP X)
  → map (λ f y → g (f y)) (merge x)
  ≡ merge (λ y → map g (x y))
map-merge {ℓP} {ℓY = ℓY} g x =
  mk≡ l→r r→l λ _ _ → ≡.refl
  where
  l→r : map (λ f y → g (f y)) (merge x) ↓
    → merge (λ y → map g (x y)) ↓
  l→r (∧i tt* , x↓) y = ∧i tt* , x↓ y
  r→l : merge (λ y → map g (x y)) ↓
    → map (λ f y → g (f y)) (merge x) ↓
  r→l x↓ = ∧i tt* , λ y → x↓ y .∧e₂
