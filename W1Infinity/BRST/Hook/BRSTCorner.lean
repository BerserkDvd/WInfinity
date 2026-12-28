module

public import W1Infinity.BRST.Hook.HookCosetStress

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The algebras `Y_{L,M,N}[Ψ]`, defined by Drinfeld–Sokolov and BRST reduction

`brstCorner L M N Ψ` is the algebra `Y_{L,M,N}[Ψ]` of Gaiotto and Rapčák (arXiv:1703.00982) for all numbers `L`, `M`,
`N`, defined by Drinfeld–Sokolov and BRST reduction:

* for `N > M` the reduction of `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` by `𝔤𝔩(M|L)`, where `W` is the Drinfeld–Sokolov reduction of
  `V^Ψ(𝔤𝔩(N|L))` for a Jordan block of the size `N - M`,
* for `N < M` the same with `N` and `M` exchanged and `1 - Ψ` in place of `Ψ`,
* for `N = M` the reduction of `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb ⊗ V^{1-Ψ}(𝔤𝔩(N|L))` by `𝔤𝔩(N|L)`.

The definition makes sense for every `Ψ`. The reduction by `𝔤𝔩(M|L)` is the cohomology in the ghost number zero of the
complex relative to all zero modes of `𝔤𝔩(M|L)`, the odd ones included. If `L`, `M`, `N` are all different from zero,
the paper leaves the treatment of the zero modes of the ghosts open (section 9.2), but it expects that the elements of
`Y_{L,M,N}` are `U(M|L)`-invariant words (section 9.2.3). For irrational `Ψ` the result does not depend on this choice
(`matterH0_bijective`, `hookBRSTH0_bijective`).

For `Ψ ≠ 0, 1` the complex of the BRST reduction has a conformal vector: the sum of the conformal vectors of the matter
algebra, of the second affine algebra and of the ghosts (`totalStress`).

* `brstVirasoro L M N`: the class of this vector is a conformal vector of `Y_{L,M,N}[Ψ]`.
* `brstVirasoro_centralCharge`: its central charge is the function `c_{L,M,N}[Ψ]` of Gaiotto and Rapčák, for all `L`,
  `M`, `N` and all `Ψ ≠ 0, 1`.

*Proof.* The cocycles of the ghost number zero form a vertex subalgebra of the complex, which contains the total
conformal vector, and the cohomology is a quotient of this subalgebra.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE Hook
open Cohomology (Currents virasoroOfInjective virasoroOfSurjective)
open Cohomology.GlSuper (glForm)

/-! ### The conformal vector of a BRST reduction -/

section Gauge

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}

/-- **The conformal vector of a BRST reduction.** Let `v` be a conformal vector of the matter algebra `A` for which the
currents of `𝔤𝔩(M|L)` are primary fields of the weight one. Then the class of the total conformal vector is a conformal
vector of the BRST cohomology relative to `J`, with the central charge of the total conformal vector. -/
def gaugeVirasoro {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] (h1 : Ψ ≠ 1)
    (X : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A) (v : VirasoroElement K A)
    (hv : ∀ (a : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X a) v.omega = if n = 1 then X.X a else 0) (J : Set (I × I)) :
    VirasoroElement K ((gaugeData X).matter.H J 0) :=
  virasoroOfSurjective ((gaugeData X).matter.cohomologyClass_surjective J)
    (virasoroOfInjective (f := ((gaugeData X).matter.cocycleSubalgebra J).valHom) Subtype.val_injective
      (totalVirasoro p h1 v) (ω := ⟨totalStress p Ψ v.omega, totalStress_mem_cocycles h1 X hv J⟩) rfl)

variable (p) (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1)

/-- **The conformal vector of the BRST reduction for `N = M`**: the class of the total conformal vector. -/
def matterBRSTVirasoro : VirasoroElement K (matterH0 p Ψ) :=
  gaugeVirasoro h1 (matterCurrents p Ψ) (matterVirasoro p h0) (matterCurrents_matterStress p h0 h1) Set.univ

/-- **The conformal vector of the BRST reduction for `N = M + n`**: the class of the total conformal vector. -/
def hookBRSTVirasoro {n : ℕ} (q : Fin n) : VirasoroElement K (hookBRSTH0 p q Ψ) :=
  gaugeVirasoro h1 (reductionCurrents p q Ψ) (reductionVirasoro p q h0) (reductionCurr_reductionStress p q h0) Set.univ

/-- The conformal vector of `matterBRSTVirasoro` is the class of the total conformal vector. -/
theorem matterBRSTVirasoro_omega : (matterBRSTVirasoro p h0 h1).omega =
    (gaugeData (matterCurrents p Ψ)).matter.cohomologyClass Set.univ
      ⟨totalStress p Ψ (matterStress p Ψ), totalStress_matterStress_mem p h0 h1 Set.univ⟩ := rfl

/-- The conformal vector of `hookBRSTVirasoro` is the class of the total conformal vector. -/
theorem hookBRSTVirasoro_omega {n : ℕ} (q : Fin n) : (hookBRSTVirasoro p h0 h1 q).omega =
    (gaugeData (reductionCurrents p q Ψ)).matter.cohomologyClass Set.univ
      ⟨totalStress p Ψ (reductionStress p q h0), totalStress_reductionStress_mem p q h0 h1 Set.univ⟩ := rfl

/-- The central charge of the BRST reduction for `N = M` is the central charge of the coset. -/
theorem matterBRSTVirasoro_centralCharge :
    (matterBRSTVirasoro p h0 h1).centralCharge = (cosetVirasoro p h0 h1).centralCharge :=
  totalVirasoro_centralCharge p h1 _

/-- The central charge of the BRST reduction for `N = M + n` is the central charge of the coset. -/
theorem hookBRSTVirasoro_centralCharge {n : ℕ} (q : Fin n) :
    (hookBRSTVirasoro p h0 h1 q).centralCharge = (hookCosetVirasoro p q h0 h1).centralCharge :=
  totalVirasoro_reductionVirasoro_centralCharge p q h0 h1

end Gauge

universe u

/-! ### The definition -/

/-- A vertex algebra over `K`, together with its underlying vector space. -/
structure BundledVertexAlgebra (K : Type u) [Field K] [Algebra ℚ K] where
  /-- The vector space. -/
  carrier : Type u
  /-- The addition. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The multiplication with scalars. -/
  [module : Module K carrier]
  /-- The products. -/
  [vertexAlgebra : VertexAlgebra K carrier]

attribute [instance] BundledVertexAlgebra.addCommGroup BundledVertexAlgebra.module BundledVertexAlgebra.vertexAlgebra

variable {K : Type u} [Field K] [Algebra ℚ K]

/-- The column in the middle of `n ≥ 1` columns. For even `n` this is the left one of the two columns in the middle. The
Drinfeld–Sokolov reduction uses a good grading, which is given by the column of the indices of `𝔤𝔩(M|L)`. For odd `n`
the middle column belongs to the grading of the `𝔰𝔩₂`-triple of the nilpotent element. For even `n` and `M + L > 0` that
grading is not integral. For irrational `Ψ` the other columns lead to isomorphic algebras
(`nonempty_YAlgebra_equiv_hookBRSTH0`). -/
def middleColumn {n : ℕ} (h : 0 < n) : Fin n := ⟨(n - 1) / 2, by omega⟩

/-- **The algebra `Y_{L,M,N}[Ψ]`, defined by Drinfeld–Sokolov and BRST reduction**: the cohomology in the ghost number
zero of the complexes in the list at the beginning of this file. -/
def brstCorner (L M N : ℕ) (Ψ : K) : BundledVertexAlgebra K :=
  if h : M < N then ⟨hookBRSTH0 (blockParity M L) (middleColumn (Nat.sub_pos_of_lt h)) Ψ⟩
  else if h : N < M then ⟨hookBRSTH0 (blockParity N L) (middleColumn (Nat.sub_pos_of_lt h)) (1 - Ψ)⟩
  else ⟨matterH0 (blockParity N L) Ψ⟩

/-- The definition of `Y_{L,M,N}[Ψ]` for `N > M`. -/
theorem brstCorner_of_lt (L : ℕ) {M N : ℕ} (h : M < N) (Ψ : K) :
    brstCorner L M N Ψ = ⟨hookBRSTH0 (blockParity M L) (middleColumn (Nat.sub_pos_of_lt h)) Ψ⟩ := dite_eq_left h

/-- The definition of `Y_{L,M,N}[Ψ]` for `N < M`. -/
theorem brstCorner_of_gt (L : ℕ) {M N : ℕ} (h : N < M) (Ψ : K) :
    brstCorner L M N Ψ = ⟨hookBRSTH0 (blockParity N L) (middleColumn (Nat.sub_pos_of_lt h)) (1 - Ψ)⟩ :=
  (dite_eq_right h.not_gt).trans (dite_eq_left h)

/-- The definition of `Y_{L,M,N}[Ψ]` for `N = M`. -/
theorem brstCorner_of_eq (L : ℕ) {M N : ℕ} (h : M = N) (Ψ : K) :
    brstCorner L M N Ψ = ⟨matterH0 (blockParity N L) Ψ⟩ :=
  (dite_eq_right h.not_lt).trans (dite_eq_right h.not_gt)

/-! ### The conformal vector of `Y_{L,M,N}[Ψ]` -/

/-- A conformal vector of a vertex algebra `B` is a conformal vector of every vertex algebra that is equal to `B`. -/
def BundledVertexAlgebra.virasoroOfEq {A B : BundledVertexAlgebra K} (e : A = B) (v : VirasoroElement K B.carrier) :
    VirasoroElement K A.carrier := e ▸ v

open BundledVertexAlgebra (virasoroOfEq)

/-- **The conformal vector of `Y_{L,M,N}[Ψ]`**, defined by Drinfeld–Sokolov and BRST reduction, for `Ψ ≠ 0, 1`. It is
the class of the sum of the conformal vectors of the matter algebra, of the second affine algebra and of the ghosts.
The three cases are those of `brstCorner`. -/
def brstVirasoro (L M N : ℕ) {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) : VirasoroElement K (brstCorner L M N Ψ).carrier :=
  if h : M < N then virasoroOfEq (brstCorner_of_lt L h Ψ) (hookBRSTVirasoro (blockParity M L) h0 h1 _)
  else if h' : N < M then virasoroOfEq (brstCorner_of_gt L h' Ψ) (hookBRSTVirasoro (blockParity N L)
    (sub_ne_zero.mpr h1.symm) (fun e => h0 (sub_eq_self.mp e)) _)
  else virasoroOfEq (brstCorner_of_eq L (by omega) Ψ) (matterBRSTVirasoro (blockParity N L) h0 h1)

private theorem virasoroOfEq_centralCharge {A B : BundledVertexAlgebra K} (e : A = B)
    (v : VirasoroElement K B.carrier) : (virasoroOfEq e v).centralCharge = v.centralCharge := by
  subst e; rfl

/-- **The central charge of `Y_{L,M,N}[Ψ]`**, defined by Drinfeld–Sokolov and BRST reduction, for all `L`, `M`, `N` and
all `Ψ ≠ 0, 1`. The right hand side is the function `c_{L,M,N}[Ψ]` of Gaiotto and Rapčák, as it is written in the
appendix "General central charge" of arXiv:1703.00982. -/
theorem brstVirasoro_centralCharge (L M N : ℕ) {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    (brstVirasoro L M N h0 h1).centralCharge =
      Ψ⁻¹ * ((L - N) * ((L - N) ^ 2 - 1)) + Ψ * ((M - N) * ((M - N) ^ 2 - 1)) +
        (Ψ - 1)⁻¹ * ((M - L) * ((M - L) ^ 2 - 1)) + (2 * N + M - 3 * L) * (N - M) ^ 2 + L - N := by
  have _ : CharZero K := algebraRat.charZero K
  have h2 := sub_ne_zero.mpr h1
  rcases lt_trichotomy M N with h | rfl | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [brstVirasoro, dite_eq_left h, virasoroOfEq_centralCharge, hookBRSTVirasoro_centralCharge,
      hookCosetVirasoro_centralCharge, hookLevel, sdim_eq, evenCount_blockParity, oddCount_blockParity]
    unfold W1Infinity.centralCharge sigma₂ sigma₃ eps₃
    rw [show M + n + 1 - M = n + 1 by omega]
    push_cast
    field_simp
    ring
  · rw [brstVirasoro, dite_eq_right (lt_irrefl M), dite_eq_right (lt_irrefl M), virasoroOfEq_centralCharge,
      matterBRSTVirasoro_centralCharge, (cosetVirasoro_centralCharge _ h0 h1).1, sdim_eq, evenCount_blockParity,
      oddCount_blockParity]
    field_simp
    ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [brstVirasoro, dite_eq_right h.not_gt, dite_eq_left h, virasoroOfEq_centralCharge,
      hookBRSTVirasoro_centralCharge, hookCosetVirasoro_centralCharge, hookLevel, sdim_eq, evenCount_blockParity,
      oddCount_blockParity]
    -- put `Ψ = 1 - x`
    obtain ⟨x, rfl⟩ : ∃ x, Ψ = 1 - x := ⟨1 - Ψ, by ring⟩
    have h5 : x ≠ 0 := fun e => h1 (by rw [e, sub_zero])
    have h6 : x - 1 ≠ 0 := fun e => h0 (by linear_combination -e)
    rw [show N + n + 1 - N = n + 1 by omega, sub_sub_cancel, show 1 - x - 1 = -x by ring, ← neg_sub x 1, inv_neg,
      inv_neg]
    unfold W1Infinity.centralCharge sigma₂ sigma₃ eps₃
    push_cast
    field_simp
    ring

end W1Infinity.BRST
