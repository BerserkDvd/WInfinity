module

public import W1Infinity.Boxes.Modules.PlanePartitionModules

import Mathlib.Tactic.FinCases
import W1Infinity.Boxes.Recognition.IrreducibleCuts
import W1Infinity.Boxes.Legs.LegTypeCuts
import W1Infinity.Boxes.TensorProducts.LowestTensors
import W1Infinity.Boxes.Recognition.LowestVectors

/-!
# Systems of modules that are related by restriction maps

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. This file contains an
induction that identifies all modules of a family with modules of plane partitions (`IsPlanePartitionModule`). In the
application the members of the family are the modules of the line operators of the corner algebras `Y_{L,M,N}`. The
induction uses only a list of properties of the family, which are collected in the definition of `IsLineSystem`.

**The family.** Let `l` and `m` be Young diagrams. The cells of a Young diagram are the pairs (row, column), counted
from zero. Let `Λ = (∅, l, mᵗ)`.

* `U₀ M L l m` is a module of `W_{1+∞}` at the level of the box `(L, M, M)`.
* `U n q M L l m`, for `0 ≤ q ≤ n`, is a module at the level of the box `(L, M, M + n + 1)`. So the difference of the
  last two coordinates of the box is `n + 1`. Nothing depends on `q` in the end.

Only those labels are of interest for which the box lies outside of the legs. This means that `(M, L)` is not a cell of
`m`, and that `(M, L)`, or `(M + n + 1, L)`, respectively, is not a cell of `l`.

**The assumptions** (`IsLineSystem`). For all such labels the modules are different from zero, and they are bounded by
the numbers of the plane partitions with the legs `Λ` that do not contain the box (`IsBounded`). The modules for one
index, `U 0 0 0 0 l ∅`, `U₀ 1 0 l m` and `U₀ 0 1 l m`, are the irreducible modules for the legs `Λ`. There are the
following homomorphisms. The level of a tensor product is the sum of the levels of the factors, and all homomorphisms to
tensor products are injective (`EmbedsInTensor`).

* `blocks`: `U₀ M L l m → U₀ M₁ L₁ l' m' ⊗ U₀ M₂ L₂ l'' m''` for `M = M₁ + M₂` and `L = L₁ + L₂`. Here `l''` is the part
  of `l` that consists of the cells `(p, q)` with `p ≥ M₁` and `q ≥ L₁` (`innerPart`), and `l'` is the remaining part
  (`outerPart`). The diagrams `m'` and `m''` are defined in the same way.
* `firstRow₀`: `U 0 0 M L l m → U 0 0 0 0 l' ∅ ⊗ U₀ M L l'' m`, where `l'` is the first row of `l`, and `l''` is `l`
  without the first row.
* `firstRow`: `U (n+1) q M L l m → U 0 0 0 0 l' ∅ ⊗ U n q M L l'' m` for `0 ≤ q ≤ n`, with the same `l'` and `l''`. So
  `q` is not the last one of the indices `0, …, n + 1`.
* `lastRow`: `U (n+1) (q+1) M L l m → U n q M L l' m ⊗ U 0 0 0 0 l'' ∅` for `0 ≤ q ≤ n`. Here `l''` is the part of the
  row `M + n + 1` of `l` to the right of the first `L` cells, and `l'` is the remaining part of `l`. The row `M + n + 1`
  is the last one that can have more than `L` cells.
* `reduction`: a homomorphism `U n q (M+k) (L+k) l m → U n q M L l m` different from zero. It need not be injective.

**The theorem** (`IsLineSystem.isPlanePartitionModule₀`, `IsLineSystem.isPlanePartitionModule`). For all these labels
`U₀ M L l m` and `U n q M L l m` are modules of plane partitions for the legs `Λ` and the box `(L, M, M)` or
`(L, M, M + n + 1)`. So they have a basis that is labelled by the plane partitions, they are irreducible if and only if
the box is tight, and they are determined by the labels up to isomorphism. The annihilators of these modules are the
ideals of the boxes (`IsLineSystem.annihilator₀`, `IsLineSystem.annihilator`).

*Proof.* Tight boxes are treated first, by the theorem `IsBounded.isTightModule_of_tensor`. For `L = 0` one uses
`blocks` with `M₂ = 1`, `L₂ = 0` and an induction on `M`, for `M = 0` one uses `blocks` with `M₂ = 0`, `L₂ = 1` and an
induction on `L`, and the general case follows with `blocks` for `L₁ = 0`, `M₂ = 0`. Then the modules `U n q M L l m`
for tight boxes are treated by induction on `n`, with `firstRow₀`, `firstRow` and, if `q` is the last index, with
`lastRow`. The boxes of the two factors are tight, too (`IsTight.outerLegs`, `IsTight.innerLegs`).

If the box `(L, M, M + n + 1)` is not tight, then `(L - k, M - k, M - k + n + 1)` is tight for some `k ≥ 1`. By
`reduction` and `IsBounded.hasLowest_of_isHom` the module contains a lowest vector. For the modules `U₀ M L l m` one
gets a lowest vector by `firstRow₀` for a diagram `l₊` that arises from `l` by adding a sufficiently long first row
(`IsBounded.hasLowest_of_tensor`).

The annihilator of every nonzero submodule is contained in the ideal of the box (`IsLineSystem.isBoxFaithful₀`,
`IsLineSystem.isBoxFaithful`), because this is true for the irreducible modules for tight boxes, and the homomorphisms
are injective. The lowest vector has the leg type `Λ`. This follows from `hasLegType_of_family`, applied to the modules
`U (n+s) (q+s) M L l m` and `lastRow`, and to the modules `U₀ M (L+s) l m` and `blocks`. So the modules are modules of
plane partitions by the criterion `IsBounded.isPlanePartitionModule`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet
open VertexModule (IsHom IsIrreducible annihilator)
open scoped TensorProduct

attribute [local instance] tensorModule

/-! ### Homomorphisms between modules whose levels are given by different expressions -/

section Maps

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ κ ψ χ : K) (U A B : Type*) [AddCommGroup U] [Module K U]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [VertexModule K (W1Inf K ε₁ ε₂ κ) U]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) A] [VertexModule K (W1Inf K ε₁ ε₂ χ) B]

/-- **Embeddings into tensor products.** The level `κ` of `U` is the sum of the levels `ψ` and `χ` of `A` and `B`, and
there is an injective homomorphism of modules of `W_{1+∞}` from `U` to `A ⊗ B`. -/
def EmbedsInTensor : Prop :=
  ∃ (h : κ = ψ + χ) (g : U →ₗ[K] A ⊗[K] B),
    (letI := castModule ε₁ ε₂ h (A ⊗[K] B); IsHom K (W1Inf K ε₁ ε₂ κ) g) ∧ Function.Injective g

/-- **Homomorphisms different from zero.** The levels `κ` and `ψ` of `U` and `A` are equal, and there is a homomorphism
`F ≠ 0` of modules of `W_{1+∞}` from `U` to `A`. -/
def HasNonzeroHom : Prop :=
  ∃ (h : κ = ψ) (F : U →ₗ[K] A), (letI := castModule ε₁ ε₂ h A; IsHom K (W1Inf K ε₁ ε₂ κ) F) ∧ F ≠ 0

variable {ε₁ ε₂ κ ψ χ U A B}

variable {U' A' B' : Type*} [AddCommGroup U'] [Module K U'] [AddCommGroup A'] [Module K A'] [AddCommGroup B']
  [Module K B']

/-- An injective homomorphism `g : U' → A ⊗ B` is an embedding, if the level of `U'` is given as `ψ + χ`. -/
theorem EmbedsInTensor.of_isHom [VertexModule K (W1Inf K ε₁ ε₂ (ψ + χ)) U'] {g : U' →ₗ[K] A ⊗[K] B}
    (hg : IsHom K (W1Inf K ε₁ ε₂ (ψ + χ)) g) (hi : Function.Injective g) :
    EmbedsInTensor ε₁ ε₂ (ψ + χ) ψ χ U' A B := ⟨rfl, g, hg, hi⟩

/-- A homomorphism `F ≠ 0` between two modules whose levels are given by the same expression. -/
theorem HasNonzeroHom.of_isHom [VertexModule K (W1Inf K ε₁ ε₂ ψ) U'] {F : U' →ₗ[K] A} (hF : IsHom K (W1Inf K ε₁ ε₂ ψ) F)
    (h0 : F ≠ 0) : HasNonzeroHom ε₁ ε₂ ψ ψ U' A := ⟨rfl, F, hF, h0⟩

variable [VertexModule K (W1Inf K ε₁ ε₂ κ) U'] [VertexModule K (W1Inf K ε₁ ε₂ ψ) A']
  [VertexModule K (W1Inf K ε₁ ε₂ χ) B']

/-- **Other modules in an embedding.** Let `U` embed into `A ⊗ B`, and let `U' → U`, `A → A'` and `B → B'` be injective
homomorphisms, for example isomorphisms. Then `U'` embeds into `A' ⊗ B'`. -/
theorem EmbedsInTensor.map (h : EmbedsInTensor ε₁ ε₂ κ ψ χ U A B) {f : U' →ₗ[K] U} (hf : IsHom K (W1Inf K ε₁ ε₂ κ) f)
    (hfi : Function.Injective f) {a : A →ₗ[K] A'} (ha : IsHom K (W1Inf K ε₁ ε₂ ψ) a) (hai : Function.Injective a)
    {b : B →ₗ[K] B'} (hb : IsHom K (W1Inf K ε₁ ε₂ χ) b) (hbi : Function.Injective b) :
    EmbedsInTensor ε₁ ε₂ κ ψ χ U' A' B' := by
  obtain ⟨hκ, g, hg, hi⟩ := h
  subst hκ
  have h1 : IsHom K (W1Inf K ε₁ ε₂ (ψ + χ)) g := hg
  exact .of_isHom ((isHom_tensorModule_map ha hb).comp (h1.comp hf))
    ((TensorProduct.map_injective_of_flat_flat a b hai hbi).comp (hi.comp hfi))

/-- **Other modules in a homomorphism.** If there is a homomorphism `F ≠ 0` from `U` to `A`, and if `U' → U` is a
surjective and `A → A'` an injective homomorphism, then there is a homomorphism different from zero from `U'` to `A'`.
-/
theorem HasNonzeroHom.map (h : HasNonzeroHom ε₁ ε₂ κ ψ U A) {f : U' →ₗ[K] U} (hf : IsHom K (W1Inf K ε₁ ε₂ κ) f)
    (hfs : Function.Surjective f) {a : A →ₗ[K] A'} (ha : IsHom K (W1Inf K ε₁ ε₂ ψ) a) (hai : Function.Injective a) :
    HasNonzeroHom ε₁ ε₂ κ ψ U' A' := by
  obtain ⟨hκ, F, hF, h0⟩ := h
  subst hκ
  have h1 : IsHom K (W1Inf K ε₁ ε₂ κ) F := hF
  refine .of_isHom (F := a ∘ₗ F ∘ₗ f) (ha.comp (h1.comp hf)) fun h2 => h0 (LinearMap.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := hfs x
  exact hai ((LinearMap.congr_fun h2 y).trans (map_zero a).symm)

end Maps

/-! ### The assumptions -/

section System

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ : K) (ψ₀ : ℕ → ℕ → K) (ψ : ℕ → ℕ → ℕ → K)
  (U₀ : ℕ → ℕ → YoungDiagram → YoungDiagram → Type*) [∀ M L l m, AddCommGroup (U₀ M L l m)]
  [∀ M L l m, Module K (U₀ M L l m)] [∀ M L l m, VertexModule K (W1Inf K ε₁ ε₂ (ψ₀ M L)) (U₀ M L l m)]
  (U : (n : ℕ) → Fin (n + 1) → ℕ → ℕ → YoungDiagram → YoungDiagram → Type*)
  [∀ n q M L l m, AddCommGroup (U n q M L l m)] [∀ n q M L l m, Module K (U n q M L l m)]
  [∀ n q M L l m, VertexModule K (W1Inf K ε₁ ε₂ (ψ n M L)) (U n q M L l m)]

/-- **Systems of modules that are related by restriction maps.** The modules `U₀ M L l m` have the level `ψ₀ M L`, which
belongs to the box `(L, M, M)`, and the modules `U n q M L l m`, `0 ≤ q ≤ n`, have the level `ψ n M L`, which belongs to
the box `(L, M, M + n + 1)`. The conditions are explained at the beginning of the file. -/
structure IsLineSystem : Prop where
  /-- The level of the modules `U₀ M L l m`. -/
  level₀ : ∀ M L, sigma₃ ε₁ ε₂ * ψ₀ M L + boxWeight ε₁ ε₂ ![L, M, M] = 0
  /-- The level of the modules `U n q M L l m`. -/
  level : ∀ n M L, sigma₃ ε₁ ε₂ * ψ n M L + boxWeight ε₁ ε₂ ![L, M, M + (n + 1)] = 0
  /-- The modules `U₀ M L l m` are bounded by the numbers of the plane partitions. -/
  isBounded₀ : ∀ {M L : ℕ} {l m : YoungDiagram}, (M, L) ∉ l → (M, L) ∉ m →
    IsBounded ε₁ ε₂ (ψ₀ M L) ![⊥, l, m.transpose] ![L, M, M] (U₀ M L l m)
  /-- The modules `U₀ M L l m` are not zero. -/
  nontrivial₀ : ∀ {M L : ℕ} {l m : YoungDiagram}, (M, L) ∉ l → (M, L) ∉ m → Nontrivial (U₀ M L l m)
  /-- The modules `U n q M L l m` are bounded by the numbers of the plane partitions. -/
  isBounded : ∀ {n : ℕ} (q : Fin (n + 1)) {M L : ℕ} {l m : YoungDiagram}, (M + (n + 1), L) ∉ l → (M, L) ∉ m →
    IsBounded ε₁ ε₂ (ψ n M L) ![⊥, l, m.transpose] ![L, M, M + (n + 1)] (U n q M L l m)
  /-- The modules `U n q M L l m` are not zero. -/
  nontrivial : ∀ {n : ℕ} (q : Fin (n + 1)) {M L : ℕ} {l m : YoungDiagram}, (M + (n + 1), L) ∉ l → (M, L) ∉ m →
    Nontrivial (U n q M L l m)
  /-- The modules for `M = L = 0`, `n = 0` and a diagram `l` with at most one row are irreducible, with the function of
  the legs. -/
  oneRow : ∀ {l : YoungDiagram}, (1, 0) ∉ l →
    IsTightModule ε₁ ε₂ (ψ 0 0 0) ![⊥, l, (⊥ : YoungDiagram).transpose] ![0, 0, 1] (U 0 0 0 0 l ⊥)
  /-- The modules for `M = 1`, `L = 0` are irreducible, with the function of the legs. -/
  oneEven : ∀ {l m : YoungDiagram}, (1, 0) ∉ l → (1, 0) ∉ m →
    IsTightModule ε₁ ε₂ (ψ₀ 1 0) ![⊥, l, m.transpose] ![0, 1, 1] (U₀ 1 0 l m)
  /-- The modules for `M = 0`, `L = 1` are irreducible, with the function of the legs. -/
  oneOdd : ∀ {l m : YoungDiagram}, (0, 1) ∉ l → (0, 1) ∉ m →
    IsTightModule ε₁ ε₂ (ψ₀ 0 1) ![⊥, l, m.transpose] ![1, 0, 0] (U₀ 0 1 l m)
  /-- The restriction to two blocks. -/
  blocks : ∀ {M L M₁ L₁ M₂ L₂ : ℕ} {l m : YoungDiagram}, M₁ + M₂ = M → L₁ + L₂ = L → (M, L) ∉ l → (M, L) ∉ m →
    EmbedsInTensor ε₁ ε₂ (ψ₀ M L) (ψ₀ M₁ L₁) (ψ₀ M₂ L₂) (U₀ M L l m)
      (U₀ M₁ L₁ (outerPart l M₁ L₁) (outerPart m M₁ L₁)) (U₀ M₂ L₂ (innerPart l M₁ L₁) (innerPart m M₁ L₁))
  /-- The first row is split off, for `n = 0`. -/
  firstRow₀ : ∀ {M L : ℕ} {l m : YoungDiagram}, (M + 1, L) ∉ l → (M, L) ∉ m →
    EmbedsInTensor ε₁ ε₂ (ψ 0 M L) (ψ 0 0 0) (ψ₀ M L) (U 0 0 M L l m) (U 0 0 0 0 (outerPart l 1 0) ⊥)
      (U₀ M L (innerPart l 1 0) m)
  /-- The first row is split off, for an index `q` that is not the last one. -/
  firstRow : ∀ {n : ℕ} (q : Fin (n + 1)) {M L : ℕ} {l m : YoungDiagram}, (M + (n + 2), L) ∉ l → (M, L) ∉ m →
    EmbedsInTensor ε₁ ε₂ (ψ (n + 1) M L) (ψ 0 0 0) (ψ n M L) (U (n + 1) q.castSucc M L l m)
      (U 0 0 0 0 (outerPart l 1 0) ⊥) (U n q M L (innerPart l 1 0) m)
  /-- The part of the last row to the right of the first `L` cells is split off, for an index `q` that is not the first
  one. -/
  lastRow : ∀ {n : ℕ} (q : Fin (n + 1)) {M L : ℕ} {l m : YoungDiagram}, (M + (n + 2), L) ∉ l → (M, L) ∉ m →
    EmbedsInTensor ε₁ ε₂ (ψ (n + 1) M L) (ψ n M L) (ψ 0 0 0) (U (n + 1) q.succ M L l m)
      (U n q M L (outerPart l (M + (n + 1)) L) m) (U 0 0 0 0 (innerPart l (M + (n + 1)) L) ⊥)
  /-- A homomorphism from the module for `(M + k, L + k)` to the module for `(M, L)`. -/
  reduction : ∀ {n : ℕ} (q : Fin (n + 1)) (k : ℕ) {M L : ℕ} {l m : YoungDiagram}, (M + (n + 1), L) ∉ l → (M, L) ∉ m →
    HasNonzeroHom ε₁ ε₂ (ψ n (M + k) (L + k)) (ψ n M L) (U n q (M + k) (L + k) l m) (U n q M L l m)

end System

/-! ### The induction -/

/-- A box with given coordinates as the sum of two boxes. -/
theorem box_add {a b c a' b' c' a'' b'' c'' : ℕ} (h0 : a + a' = a'') (h1 : b + b' = b'') (h2 : c + c' = c'') :
    (![a, b, c] + ![a', b', c'] : Box) = ![a'', b'', c''] := by
  subst h0 h1 h2
  exact funext fun i => by fin_cases i <;> rfl

/-- **The induction step for tight boxes**, for an embedding into a tensor product. -/
theorem IsBounded.isTightModule_of_embedsInTensor {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K}
    (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ χ κ : K} {Λ Λ₁ Λ₂ : Fin 3 → YoungDiagram} {N N₁ N₂ : Box}
    (hN : N₁ + N₂ = N) (h₁ : outerLegs Λ N₁ = Λ₁) (h₂ : innerLegs Λ N₁ = Λ₂) (hNt : IsTight Λ N) {M P U : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P] [AddCommGroup U] [Module K U]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [VertexModule K (W1Inf K ε₁ ε₂ χ) P] [VertexModule K (W1Inf K ε₁ ε₂ κ) U]
    (hU0 : Nontrivial U) (hU : IsBounded ε₁ ε₂ κ Λ N U) (hg : EmbedsInTensor ε₁ ε₂ κ ψ χ U M P)
    (hM : IsTightModule ε₁ ε₂ ψ Λ₁ N₁ M) (hP : IsTightModule ε₁ ε₂ χ Λ₂ N₂ P) : IsTightModule ε₁ ε₂ κ Λ N U := by
  obtain ⟨hκ, g, hg, hi⟩ := hg
  refine hU.isTightModule_of_tensor hε hκ hN h₁ h₂ hNt hM hP hg fun h0 => ?_
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  exact hu (hi (by rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]))

namespace IsLineSystem

universe u v w

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ₀ : ℕ → ℕ → K}
  {ψ : ℕ → ℕ → ℕ → K} {U₀ : ℕ → ℕ → YoungDiagram → YoungDiagram → Type v} [∀ M L l m, AddCommGroup (U₀ M L l m)]
  [∀ M L l m, Module K (U₀ M L l m)] [∀ M L l m, VertexModule K (W1Inf K ε₁ ε₂ (ψ₀ M L)) (U₀ M L l m)]
  {U : (n : ℕ) → Fin (n + 1) → ℕ → ℕ → YoungDiagram → YoungDiagram → Type w}
  [∀ n q M L l m, AddCommGroup (U n q M L l m)] [∀ n q M L l m, Module K (U n q M L l m)]
  [∀ n q M L l m, VertexModule K (W1Inf K ε₁ ε₂ (ψ n M L)) (U n q M L l m)]
  (S : IsLineSystem ε₁ ε₂ ψ₀ ψ U₀ U) {M L : ℕ} {l m : YoungDiagram}

include hε S

/-! #### Tight boxes -/

/-- The modules `U₀ M 0 l m`, by induction on `M`. -/
private theorem tight_even (hl : (M, 0) ∉ l) (hm : (M, 0) ∉ m) :
    IsTightModule ε₁ ε₂ (ψ₀ M 0) ![⊥, l, m.transpose] ![0, M, M] (U₀ M 0 l m) := by
  induction M generalizing l m with
  | zero =>
    have := S.nontrivial₀ hl hm
    have h0 : (![0, 0, 0] : Box) = 0 := funext fun i => by fin_cases i <;> rfl
    exact (S.isBounded₀ hl hm).isTightModule_of_eq_zero hε (S.level₀ 0 0) h0
      (corner_notMem_legs_iff.mpr ⟨hl, hm⟩)
  | succ M ih =>
    have hN : (![0, M, M] + ![0, 1, 1] : Box) = ![0, M + 1, M + 1] := box_add rfl rfl rfl
    have h1 := corner_notMem_legs_iff.mpr ⟨hl, hm⟩
    refine (S.isBounded₀ hl hm).isTightModule_of_embedsInTensor hε hN (outerLegs_transpose l m 0 M M)
      (innerLegs_transpose l m 0 M M) (isTight_of_eq_zero h1 ⟨0, rfl⟩) (S.nontrivial₀ hl hm)
        (S.blocks (M₁ := M) (M₂ := 1) (L₁ := 0) (L₂ := 0) rfl rfl hl hm) (ih ?_ ?_) (S.oneEven ?_ ?_)
    · exact fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
    · exact fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
    · exact fun h => hl (by have := mem_innerPart.mp h; rwa [Nat.add_comm 1 M] at this)
    · exact fun h => hm (by have := mem_innerPart.mp h; rwa [Nat.add_comm 1 M] at this)

/-- The modules `U₀ 0 L l m`, by induction on `L`. -/
private theorem tight_odd (hl : (0, L) ∉ l) (hm : (0, L) ∉ m) :
    IsTightModule ε₁ ε₂ (ψ₀ 0 L) ![⊥, l, m.transpose] ![L, 0, 0] (U₀ 0 L l m) := by
  induction L generalizing l m with
  | zero => exact S.tight_even hε hl hm
  | succ L ih =>
    have hN : (![L, 0, 0] + ![1, 0, 0] : Box) = ![L + 1, 0, 0] := box_add rfl rfl rfl
    have h1 := corner_notMem_legs_iff.mpr ⟨hl, hm⟩
    refine (S.isBounded₀ hl hm).isTightModule_of_embedsInTensor hε hN (outerLegs_transpose l m L 0 0)
      (innerLegs_transpose l m L 0 0) (isTight_of_eq_zero h1 ⟨1, rfl⟩) (S.nontrivial₀ hl hm)
        (S.blocks (M₁ := 0) (M₂ := 0) (L₁ := L) (L₂ := 1) rfl rfl hl hm) (ih ?_ ?_) (S.oneOdd ?_ ?_)
    · exact fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
    · exact fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
    · exact fun h => hl (by have := mem_innerPart.mp h; rwa [Nat.add_comm 1 L] at this)
    · exact fun h => hm (by have := mem_innerPart.mp h; rwa [Nat.add_comm 1 L] at this)

/-- The modules `U₀ M L l m` for tight boxes. -/
private theorem tight₀ (h : IsTight ![⊥, l, m.transpose] ![L, M, M]) :
    IsTightModule ε₁ ε₂ (ψ₀ M L) ![⊥, l, m.transpose] ![L, M, M] (U₀ M L l m) := by
  obtain ⟨hl, hm⟩ := corner_notMem_legs_iff.mp h.notMem
  have hN : (![0, M, M] + ![L, 0, 0] : Box) = ![L, M, M] :=
    box_add (Nat.zero_add L) (Nat.add_zero M) (Nat.add_zero M)
  refine (S.isBounded₀ hl hm).isTightModule_of_embedsInTensor hε hN (outerLegs_transpose l m 0 M M)
    (innerLegs_transpose l m 0 M M) h (S.nontrivial₀ hl hm) (S.blocks (Nat.add_zero M) (Nat.zero_add L) hl hm)
      (S.tight_even hε ?_ ?_) (S.tight_odd hε ?_ ?_)
  · exact fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
  · exact fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
  · exact fun h => hl (by have := mem_innerPart.mp h; rwa [Nat.zero_add] at this)
  · exact fun h => hm (by have := mem_innerPart.mp h; rwa [Nat.zero_add] at this)

/-- The modules `U n q M L l m` for tight boxes, by induction on `n`. -/
private theorem tight {n : ℕ} (q : Fin (n + 1)) (h : IsTight ![⊥, l, m.transpose] ![L, M, M + (n + 1)]) :
    IsTightModule ε₁ ε₂ (ψ n M L) ![⊥, l, m.transpose] ![L, M, M + (n + 1)]
      (U n q M L l m) := by
  have h1 : ∀ l : YoungDiagram, (1, 0) ∉ outerPart l 1 0 := fun l h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
  induction n generalizing l m with
  | zero =>
    obtain ⟨hl, hm⟩ := corner_notMem_legs_iff.mp h.notMem
    have hN : (![0, 0, 1] + ![L, M, M] : Box) = ![L, M, M + 1] :=
      box_add (Nat.zero_add L) (Nat.zero_add M) (Nat.add_comm _ M)
    have h2 : IsTight ![⊥, innerPart l 1 0, m.transpose] ![L, M, M] := by
      rw [← hN] at h
      exact innerLegs_e₃ l m ▸ h.innerLegs
    obtain rfl : q = 0 := Fin.ext (by omega)
    exact (S.isBounded 0 hl hm).isTightModule_of_embedsInTensor hε hN (outerLegs_e₃ l m) (innerLegs_e₃ l m) h
      (S.nontrivial 0 hl hm) (S.firstRow₀ hl hm) (S.oneRow (h1 l)) (S.tight₀ hε h2)
  | succ n ih =>
    obtain ⟨hl, hm⟩ := corner_notMem_legs_iff.mp h.notMem
    rcases Fin.eq_castSucc_or_eq_last q with ⟨q, rfl⟩ | rfl
    · have hN : (![0, 0, 1] + ![L, M, M + (n + 1)] : Box) = ![L, M, M + (n + 2)] :=
        box_add (Nat.zero_add L) (Nat.zero_add M) (by omega)
      have h2 : IsTight ![⊥, innerPart l 1 0, m.transpose] ![L, M, M + (n + 1)] := by
        rw [← hN] at h
        exact innerLegs_e₃ l m ▸ h.innerLegs
      exact (S.isBounded _ hl hm).isTightModule_of_embedsInTensor hε hN (outerLegs_e₃ l m) (innerLegs_e₃ l m) h
        (S.nontrivial _ hl hm) (S.firstRow q hl hm) (S.oneRow (h1 l)) (ih q h2)
    · have hN : (![L, M, M + (n + 1)] + ![0, 0, 1] : Box) = ![L, M, M + (n + 2)] := box_add rfl rfl rfl
      have h2 : IsTight ![⊥, outerPart l (M + (n + 1)) L, m.transpose] ![L, M, M + (n + 1)] := by
        rw [← hN] at h
        exact outerLegs_last_row hm ▸ h.outerLegs
      refine (S.isBounded _ hl hm).isTightModule_of_embedsInTensor hε hN (outerLegs_last_row hm)
        (innerLegs_last_row hm) h (S.nontrivial _ hl hm) (S.lastRow (Fin.last n) hl hm) (ih _ h2)
          (S.oneRow fun h3 => hl ?_)
      have h4 := mem_innerPart.mp h3
      rwa [Nat.zero_add, show 1 + (M + (n + 1)) = M + (n + 2) by omega] at h4

/-! #### Lowest vectors -/

/-- The modules `U n q M L l m` contain a lowest vector. -/
private theorem hasLowest {n : ℕ} (q : Fin (n + 1)) (hl : (M + (n + 1), L) ∉ l) (hm : (M, L) ∉ m) :
    HasLowest ε₁ ε₂ (ψ n M L) ![⊥, l, m.transpose] (U n q M L l m) := by
  obtain ⟨k, L', M', rfl, rfl, -, h⟩ := exists_isTight_sub hl hm
  obtain ⟨hl', hm'⟩ := corner_notMem_legs_iff.mp h.notMem
  obtain ⟨hκ, F, hF, h0⟩ := S.reduction q k hl' hm'
  let := castModule ε₁ ε₂ hκ (U n q M' L' l m)
  exact (S.isBounded q hl hm).hasLowest_of_isHom (sigma₃_ne_zero_of_independent hε)
    ((isTightModule_castModule_iff hκ).mpr (S.tight hε q h)) hF h0

/-- The modules `U₀ M L l m` contain a lowest vector. -/
private theorem hasLowest₀ (hl : (M, L) ∉ l) (hm : (M, L) ∉ m) :
    HasLowest ε₁ ε₂ (ψ₀ M L) ![⊥, l, m.transpose] (U₀ M L l m) := by
  -- the diagram `l'` has a first row that is not shorter than the first row of `m`
  obtain ⟨l', rfl, hk⟩ := exists_innerPart_eq l (le_max_left (l.rowLen 0) (m.rowLen 0))
  have hl' : (M + 1, L) ∉ l' := fun h => hl (mem_innerPart.mpr h)
  have h1 : (1, 0) ∉ outerPart l' 1 0 := fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
  obtain ⟨hκ, g, hg, hi⟩ := S.firstRow₀ hl' hm
  exact (S.isBounded₀ hl hm).hasLowest_of_tensor hε hκ (outerLegs_e₃ l' m) (innerLegs_e₃ l' m)
    (missingBoxes_e₃ ((le_max_right _ _).trans_eq hk.symm)) (S.oneRow h1) (S.hasLowest hε 0 hl' hm) hg hi

/-! #### Annihilators -/

/-- The annihilators of the nonzero submodules of `U₀ M L l m` are contained in the ideal of the box `(L, M, M)`. -/
theorem isBoxFaithful₀ (hl : (M, L) ∉ l) (hm : (M, L) ∉ m) :
    IsBoxFaithful hε (ψ₀ M L) ![L, M, M] (U₀ M L l m) := by
  have hN : (![0, M, M] + ![L, 0, 0] : Box) = ![L, M, M] :=
    box_add (Nat.zero_add L) (Nat.add_zero M) (Nat.add_zero M)
  obtain ⟨hκ, g, hg, hi⟩ := S.blocks (Nat.add_zero M) (Nat.zero_add L) hl hm
  have h1 := S.tight_even hε (M := M) (l := outerPart l M 0) (m := outerPart m M 0)
    (fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩) fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
  have h2 := S.tight_odd hε (L := L) (l := innerPart l M 0) (m := innerPart m M 0)
    (fun h => hl (by have := mem_innerPart.mp h; rwa [Nat.zero_add] at this))
    fun h => hm (by have := mem_innerPart.mp h; rwa [Nat.zero_add] at this)
  exact .of_tensor_left hκ hN h1 h2.level h2.isBoxFaithful hg hi

/-- The annihilators of the nonzero submodules of `U n q M L l m` are contained in the ideal of the box
`(L, M, M + n + 1)`. -/
theorem isBoxFaithful {n : ℕ} (q : Fin (n + 1)) (hl : (M + (n + 1), L) ∉ l) (hm : (M, L) ∉ m) :
    IsBoxFaithful hε (ψ n M L) ![L, M, M + (n + 1)] (U n q M L l m) := by
  have h1 : ∀ l : YoungDiagram, (1, 0) ∉ outerPart l 1 0 := fun l h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩
  induction n generalizing l m with
  | zero =>
    have hN : (![0, 0, 1] + ![L, M, M] : Box) = ![L, M, M + 1] :=
      box_add (Nat.zero_add L) (Nat.zero_add M) (Nat.add_comm _ M)
    obtain rfl : q = 0 := Fin.ext (by omega)
    obtain ⟨hκ, g, hg, hi⟩ := S.firstRow₀ hl hm
    exact .of_tensor_left hκ hN (S.oneRow (h1 l)) (S.level₀ M L)
      (S.isBoxFaithful₀ hε (fun h => hl (mem_innerPart.mp h)) hm) hg hi
  | succ n ih =>
    rcases Fin.eq_castSucc_or_eq_last q with ⟨q, rfl⟩ | rfl
    · have hN : (![0, 0, 1] + ![L, M, M + (n + 1)] : Box) = ![L, M, M + (n + 2)] :=
        box_add (Nat.zero_add L) (Nat.zero_add M) (by omega)
      obtain ⟨hκ, g, hg, hi⟩ := S.firstRow q hl hm
      exact .of_tensor_left hκ hN (S.oneRow (h1 l)) (S.level n M L) (ih q (fun h => hl (mem_innerPart.mp h)) hm)
        hg hi
    · have hN : (![L, M, M + (n + 1)] + ![0, 0, 1] : Box) = ![L, M, M + (n + 2)] := box_add rfl rfl rfl
      obtain ⟨hκ, g, hg, hi⟩ := S.lastRow (Fin.last n) hl hm
      refine .of_tensor_right hκ hN (S.level n M L)
        (ih _ (fun h => (mem_outerPart.mp h).2 ⟨le_rfl, le_rfl⟩) hm) (S.oneRow fun h3 => hl ?_) hg hi
      have h4 := mem_innerPart.mp h3
      rwa [Nat.zero_add, show 1 + (M + (n + 1)) = M + (n + 2) by omega] at h4

/-! #### The conclusion -/

/-- **The modules `U₀ M L l m` are modules of plane partitions**, if `(M, L)` is neither a cell of `l` nor a cell of
`m`. The module `U₀ M L l m` is generated by a highest weight vector with the function of the legs `(∅, l, mᵗ)`, and it
has a basis of joint eigenvectors that is labelled by the plane partitions with these legs that do not contain the box
`(L, M, M)`. -/
theorem isPlanePartitionModule₀ (hl : (M, L) ∉ l) (hm : (M, L) ∉ m) : IsPlanePartitionModule ε₁ ε₂
    (ψ₀ M L) ![⊥, l, m.transpose] ![L, M, M] (U₀ M L l m) := by
  have hL : ∀ s, (M, L + s) ∉ l ∧ (M, L + s) ∉ m := fun s =>
    ⟨fun h => hl (l.up_left_mem le_rfl (Nat.le_add_right _ _) h),
      fun h => hm (m.up_left_mem le_rfl (Nat.le_add_right _ _) h)⟩
  have hN : ∀ s, (![L + s, M, M] + ![1, 0, 0] : Box) = ![L + (s + 1), M, M] := fun s => box_add rfl rfl rfl
  have hψ : ∀ s, ψ₀ M (L + (s + 1)) = ψ₀ M (L + s) + ψ₀ 0 1 := fun s =>
    level_eq_add hε (hN s) (S.level₀ M (L + s)) (S.level₀ 0 1) (S.level₀ M (L + (s + 1)))
  -- the second factors are the irreducible modules for the empty legs and the box `(1,0,0)`
  have hP : IsTightModule ε₁ ε₂ (ψ₀ 0 1) (fun _ => ⊥) ![1, 0, 0] (U₀ 0 1 ⊥ ⊥) :=
    bot_legs_transpose ▸ S.oneOdd (YoungDiagram.notMem_bot _) (YoungDiagram.notMem_bot _)
  obtain ⟨v, hv⟩ := S.hasLowest₀ hε hl hm
  have h1 : HasLegType hε (ψ₀ M L) ![⊥, l, m.transpose] v := by
    refine hasLegType_of_family (N := fun s => ![L + s, M, M]) (N' := ![1, 0, 0]) (i := 0) (j := 1)
      (U := fun s => U₀ M (L + s) l m) (P := fun _ => U₀ 0 1 ⊥ ⊥) hN one_ne_zero rfl (fun s => S.level₀ M (L + s))
      (fun s => S.isBounded₀ (hL s).1 (hL s).2) hψ (fun _ => hP) (fun s => ?_) (corner_notMem_legs_iff.mpr ⟨hl, hm⟩)
      (fun s => S.hasLowest₀ hε (hL s).1 (hL s).2) hv
    -- the cut at the box `(L + s, M, M)` is trivial
    have h2 := S.blocks (Nat.add_zero M) (rfl : L + s + 1 = L + (s + 1)) (hL (s + 1)).1 (hL (s + 1)).2
    rw [outerPart_of_notMem (hL s).1, outerPart_of_notMem (hL s).2, innerPart_of_notMem (hL s).1,
      innerPart_of_notMem (hL s).2] at h2
    obtain ⟨_, g, hg⟩ := h2
    exact ⟨g, hg⟩
  exact (S.isBounded₀ hl hm).isPlanePartitionModule (S.level₀ M L) (corner_notMem_legs_iff.mpr ⟨hl, hm⟩)
    (S.isBoxFaithful₀ hε hl hm) hv.1 h1

/-- **The modules `U n q M L l m` are modules of plane partitions**, if `(M + n + 1, L)` is not a cell of `l` and
`(M, L)` is not a cell of `m`. The module `U n q M L l m` is generated by a highest weight vector with the function of
the legs `(∅, l, mᵗ)`, and it has a basis of joint eigenvectors that is labelled by the plane partitions with these legs
that do not contain the box `(L, M, M + n + 1)`. -/
theorem isPlanePartitionModule {n : ℕ} (q : Fin (n + 1)) (hl : (M + (n + 1), L) ∉ l) (hm : (M, L) ∉ m) :
    IsPlanePartitionModule ε₁ ε₂ (ψ n M L) ![⊥, l, m.transpose] ![L, M, M + (n + 1)]
      (U n q M L l m) := by
  have hL : ∀ s, (M + (n + s + 1), L) ∉ l := fun s h => hl (l.up_left_mem (by omega) le_rfl h)
  have hN : ∀ s, (![L, M, M + (n + s + 1)] + ![0, 0, 1] : Box) = ![L, M, M + (n + (s + 1) + 1)] := fun s =>
    box_add rfl rfl rfl
  have hψ : ∀ s, ψ (n + (s + 1)) M L = ψ (n + s) M L + ψ 0 0 0 := fun s =>
    level_eq_add hε (hN s) (S.level (n + s) M L) (S.level 0 0 0) (S.level (n + (s + 1)) M L)
  -- the second factors are the irreducible modules for the empty legs and the box `(0,0,1)`
  have hP : IsTightModule ε₁ ε₂ (ψ 0 0 0) (fun _ => ⊥) ![0, 0, 1] (U 0 0 0 0 ⊥ ⊥) :=
    bot_legs_transpose ▸ S.oneRow (YoungDiagram.notMem_bot _)
  -- the indices `q + s ≤ n + s`
  let q' : ∀ s, Fin (n + s + 1) := fun s => s.rec q fun _ => Fin.succ
  obtain ⟨v, hv⟩ := S.hasLowest hε q hl hm
  have h1 : HasLegType hε (ψ n M L) ![⊥, l, m.transpose] v := by
    refine hasLegType_of_family (N := fun s => ![L, M, M + (n + s + 1)]) (N' := ![0, 0, 1]) (i := 2) (j := 0)
      (U := fun s => U (n + s) (q' s) M L l m) (P := fun _ => U 0 0 0 0 ⊥ ⊥) hN one_ne_zero rfl
      (fun s => S.level (n + s) M L) (fun s => S.isBounded (q' s) (hL s) hm) hψ (fun _ => hP) (fun s => ?_)
      (corner_notMem_legs_iff.mpr ⟨hl, hm⟩) (fun s => S.hasLowest hε (q' s) (hL s) hm) hv
    -- the cut at the box `(L, M, M + n + s + 1)` is trivial
    have h2 := S.lastRow (q' s) (hL (s + 1)) hm
    rw [outerPart_of_notMem (hL s), innerPart_of_notMem (hL s)] at h2
    obtain ⟨_, g, hg⟩ := h2
    exact ⟨g, hg⟩
  exact (S.isBounded q hl hm).isPlanePartitionModule (S.level n M L) (corner_notMem_legs_iff.mpr ⟨hl, hm⟩)
    (S.isBoxFaithful hε q hl hm) hv.1 h1

/-- **The annihilator of the module `U₀ M L l m`** is the ideal of the box `(L, M, M)`, the kernel of the homomorphism
from `W_{1+∞}` to the corner algebra `Y_{L,M,M}` (`ker_corner`). -/
theorem annihilator₀ (hl : (M, L) ∉ l) (hm : (M, L) ∉ m) :
    annihilator K (W1Inf K ε₁ ε₂ (ψ₀ M L)) (U₀ M L l m) = boxIdeal hε (ψ₀ M L) ![L, M, M] :=
  (S.isPlanePartitionModule₀ hε hl hm).annihilator_eq hε (S.isBoxFaithful₀ hε hl hm)

/-- **The annihilator of the module `U n q M L l m`** is the ideal of the box `(L, M, M + n + 1)`, the kernel of the
homomorphism from `W_{1+∞}` to the corner algebra `Y_{L,M,M+n+1}` (`ker_corner`). -/
theorem annihilator {n : ℕ} (q : Fin (n + 1)) (hl : (M + (n + 1), L) ∉ l) (hm : (M, L) ∉ m) :
    annihilator K (W1Inf K ε₁ ε₂ (ψ n M L)) (U n q M L l m) = boxIdeal hε (ψ n M L) ![L, M, M + (n + 1)] :=
  (S.isPlanePartitionModule hε q hl hm).annihilator_eq hε (S.isBoxFaithful hε q hl hm)

end IsLineSystem

end W1Infinity
