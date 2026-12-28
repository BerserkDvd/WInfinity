module

public import W1Infinity.BosonCoproduct
public import W1Infinity.LowSpin
public import W1Infinity.Presentation
public import W1Infinity.VertexAlgebra.BosonTensor
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The coproduct of `W_{1+∞}`

For every base ring `R` and all parameters there is a homomorphism of vertex algebras

`coprod : W1Inf R ε₁ ε₂ (ψ + χ) → W1Inf R ε₁ ε₂ ψ ⊗ W1Inf R ε₁ ε₂ χ`

with the values (`deltaGen`, here `λ = -ε₁ε₂ψ` belongs to the first factor and `ε₃ = -ε₁ - ε₂`)

`Δ u_s = u_s ⊗ 1 + ∑_r (-ε₃)^r C(λ, r) 1 ⊗ T^r u_{s-r}`
`       + ε₁ε₂ ∑_{a+b+r=s; a,b≥1} (-ε₃)^r C(λ - a, r) u_a ⊗ T^r u_b`.

The operator products of the `Δ u_s` are verified over `ℚ[ε₁, ε₂, ψ, χ]`: a vector in the tensor product vanishes if its
images in `N₁ + N₂` free bosons vanish for all `N₁`, `N₂` and nonzero rational `ε₁`, `ε₂` (`tensor_eq_zero_of_fock`).
In free bosons the `Δ u_s` are the Miura fields of `N₁ + N₂` bosons (Procházka, arXiv:1411.7697, §3.8). In Gaiotto,
Rapčák and Zhou, arXiv:2309.16929, (4.1) and §4.6, for every matrix rank, the derivatives act on the first factor.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

/-! ### Four parameters -/

/-- The ring `ℚ[ε₁, ε₂, ψ, χ]`. -/
abbrev Par4 : Type := MvPolynomial (Fin 4) ℚ

/-- Evaluation of the four parameters. -/
def par4Hom {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ χ : R) : Par4 →+* R :=
  MvPolynomial.eval₂Hom (algebraMap ℚ R) ![ε₁, ε₂, ψ, χ]

namespace Par4

/-- The parameter `ε₁`. -/
def e₁ : Par4 := MvPolynomial.X 0
/-- The parameter `ε₂`. -/
def e₂ : Par4 := MvPolynomial.X 1
/-- The level of the first factor. -/
def ψ : Par4 := MvPolynomial.X 2
/-- The level of the second factor. -/
def χ : Par4 := MvPolynomial.X 3

variable {R : Type*} [CommRing R] [Algebra ℚ R] (a b c d : R)

@[simp] theorem hom_e₁ : par4Hom a b c d e₁ = a := by simp [par4Hom, e₁]
@[simp] theorem hom_e₂ : par4Hom a b c d e₂ = b := by simp [par4Hom, e₂]
@[simp] theorem hom_ψ : par4Hom a b c d ψ = c := by simp [par4Hom, ψ]
@[simp] theorem hom_χ : par4Hom a b c d χ = d := by simp [par4Hom, χ]

end Par4

theorem level₃_ne_zero {K : Type*} [Field K] (a b : Kˣ) : (level₃ a b : K) ≠ 0 := by
  intro h
  have := mul_level₃ a b
  rw [h, mul_zero] at this
  exact one_ne_zero (α := K) (by linear_combination this)

/-- The multiples `N φ`, `N ≥ N₀`, form an infinite set. -/
theorem infinite_levels (a b : ℚˣ) (N₀ : ℕ) :
    ({x : ℚ | ∃ N : ℕ, N₀ ≤ N ∧ x = (N : ℚ) * level₃ a b}).Infinite := by
  refine Set.Infinite.mono (s := Set.range fun k : ℕ => ((k + N₀ : ℕ) : ℚ) * level₃ a b) ?_
    (Set.infinite_range_of_injective fun k k' hk => by
      have h1 := mul_right_cancel₀ (level₃_ne_zero a b) hk
      have h2 := Nat.cast_injective (R := ℚ) h1
      omega)
  rintro _ ⟨k, rfl⟩
  exact ⟨k + N₀, by omega, rfl⟩

/-- A polynomial in `ε₁, ε₂, ψ, χ` that vanishes at `ψ = N₁ φ`, `χ = N₂ φ` for all large `N₁`, `N₂`
is zero. -/
theorem par4_eq_zero {P : Par4} (N₀ : ℕ)
    (h : ∀ (a b : ℚˣ) (N₁ N₂ : ℕ), N₀ ≤ N₁ → N₀ ≤ N₂ →
      par4Hom (a : ℚ) b ((N₁ : ℚ) * level₃ a b) ((N₂ : ℚ) * level₃ a b) P = 0) : P = 0 := by
  have hinf : ({x : ℚ | x ≠ 0}).Infinite := by
    have : ({x : ℚ | x ≠ 0}) = ({0} : Set ℚ)ᶜ := by ext; simp
    rw [this]; exact (Set.finite_singleton 0).infinite_compl
  refine MvPolynomial.funext_set (R := ℚ) (σ := Fin 4)
    ![{x : ℚ | x ≠ 0}, {x : ℚ | x ≠ 0}, Set.univ, Set.univ] ?_ fun x hx => ?_
  · intro i
    fin_cases i
    · exact hinf
    · exact hinf
    · exact Set.infinite_univ
    · exact Set.infinite_univ
  · have h0 : x 0 ≠ 0 := hx 0 trivial
    have h1 : x 1 ≠ 0 := hx 1 trivial
    let a : ℚˣ := Units.mk0 _ h0
    let b : ℚˣ := Units.mk0 _ h1
    -- the polynomial in the two levels
    let G : MvPolynomial (Fin 2) ℚ := MvPolynomial.aeval
      ![MvPolynomial.C (x 0), MvPolynomial.C (x 1), MvPolynomial.X 0, MvPolynomial.X 1] P
    have hG : ∀ y : Fin 2 → ℚ, MvPolynomial.eval y G =
        MvPolynomial.eval ![x 0, x 1, y 0, y 1] P := by
      intro y
      have e : (MvPolynomial.eval y).comp (MvPolynomial.aeval
          ![MvPolynomial.C (x 0), MvPolynomial.C (x 1), MvPolynomial.X 0, MvPolynomial.X 1] :
            Par4 →ₐ[ℚ] MvPolynomial (Fin 2) ℚ).toRingHom =
          MvPolynomial.eval ![x 0, x 1, y 0, y 1] := by
        apply MvPolynomial.ringHom_ext
        · intro q; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun e P
    have hP : ∀ c d, par4Hom (x 0) (x 1) c d P = MvPolynomial.eval ![x 0, x 1, c, d] P := by
      intro c d
      have e : par4Hom (x 0) (x 1) c d = MvPolynomial.eval ![x 0, x 1, c, d] := by
        apply MvPolynomial.ringHom_ext
        · intro q; simp [par4Hom]
        · intro i; simp [par4Hom]
      rw [e]
    have hG0 : G = 0 := by
      refine MvPolynomial.funext_set (R := ℚ) (σ := Fin 2)
        (fun _ => {x : ℚ | ∃ N : ℕ, N₀ ≤ N ∧ x = (N : ℚ) * level₃ a b})
        (fun _ => infinite_levels a b N₀) fun y hy => ?_
      obtain ⟨N₁, hN₁, e₁⟩ := hy 0 trivial
      obtain ⟨N₂, hN₂, e₂⟩ := hy 1 trivial
      rw [hG, ← hP, map_zero, e₁, e₂]
      exact h a b N₁ N₂ hN₁ hN₂
    have hx4 : x = ![x 0, x 1, x 2, x 3] := by ext i; fin_cases i <;> rfl
    have h2 := hG ![x 2, x 3]
    rw [hG0, map_zero] at h2
    rw [map_zero, hx4]
    exact h2.symm

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The images of the generators -/

section Delta

variable (ε₁ ε₂ ψ χ : R)

/-- The coproduct of the generator `u_{s+1}`. -/
def deltaGen (s : ℕ) : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ :=
  gen ε₁ ε₂ ψ s ⊗ₜ vac (𝕜 := R) +
    ∑ r ∈ Finset.range (s + 1), ((-eps₃ ε₁ ε₂) ^ r * genChoose (lamOf ε₁ ε₂ ψ) r) •
      (vac (𝕜 := R) ⊗ₜ[R] ((T (𝕜 := R))^[r]) (gen ε₁ ε₂ χ (s - r))) +
    ∑ a ∈ Finset.range s, ∑ r ∈ Finset.range (s - a),
      ((ε₁ * ε₂) * ((-eps₃ ε₁ ε₂) ^ r * genChoose (lamOf ε₁ ε₂ ψ - (a + 1)) r)) •
        (gen ε₁ ε₂ ψ a ⊗ₜ[R] ((T (𝕜 := R))^[r]) (gen ε₁ ε₂ χ (s - 1 - a - r)))

variable {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₂ ψ χ} {ε₁' ε₂' ψ' χ' : S} (f : R →+* S)
  (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ') (h₄ : f χ = χ')

theorem map_deltaGen (s : ℕ) :
    TensorProduct.map (map f h₁ h₂ h₃) (map f h₁ h₂ h₄) (deltaGen ε₁ ε₂ ψ χ s) =
      deltaGen ε₁' ε₂' ψ' χ' s := by
  have h := map_isVertexHom f h₁ h₂ h₃
  have h' := map_isVertexHom f h₁ h₂ h₄
  unfold deltaGen
  rw [map_add, map_add, map_sum, map_sum, TensorProduct.map_tmul, map_gen, h'.map_vac]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smulₛₗ, TensorProduct.map_tmul, h.map_vac, h'.map_iter_T, map_gen, map_mul, map_pow,
      map_neg, map_eps₃, map_genChoose, map_lamOf, h₁, h₂, h₃]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smulₛₗ, TensorProduct.map_tmul, h'.map_iter_T, map_gen, map_gen, map_mul, map_mul,
      map_mul, map_pow, map_neg, map_eps₃, map_genChoose, map_sub, map_lamOf, map_add, map_natCast,
      map_one, h₁, h₂, h₃]

end Delta

/-! ### Free bosons -/

section Fock

variable (ε₁ ε₂ : Rˣ) (N₁ N₂ : ℕ)

/-- The realization of a tensor product in `N₁ + N₂` free bosons. -/
def fockPair : VertexAlgHom R
    (W1Inf R ε₁ ε₂ (N₁ * level₃ ε₁ ε₂) ⊗[R] W1Inf R ε₁ ε₂ (N₂ * level₃ ε₁ ε₂))
    (MultiHeisenbergVOA R (N₁ + N₂) (level₃ ε₁ ε₂)) :=
  (bosonJoin N₁ N₂ (level₃ ε₁ ε₂)).comp (tensorHom (toFock ε₁ ε₂ N₁) (toFock ε₁ ε₂ N₂))

theorem fockPair_tmul (x : W1Inf R ε₁ ε₂ (N₁ * level₃ ε₁ ε₂))
    (y : W1Inf R ε₁ ε₂ (N₂ * level₃ ε₁ ε₂)) :
    fockPair ε₁ ε₂ N₁ N₂ (x ⊗ₜ y) = MultiHeisenbergVOA.joinLinear N₁ N₂
      (toFock ε₁ ε₂ N₁ x ⊗ₜ toFock ε₁ ε₂ N₂ y) := rfl

/-- In free bosons the coproduct of `u_{s+1}` is the Miura field of `N₁ + N₂` bosons. -/
theorem fockPair_deltaGen (s : ℕ) :
    fockPair ε₁ ε₂ N₁ N₂ (deltaGen (ε₁ : R) ε₂ _ _ s) =
      miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) (N₁ + N₂) (s + 1) := by
  have e : -eps₃ (ε₁ : R) ε₂ = ε₁ + ε₂ := by unfold eps₃; ring
  rw [miura_join_split]
  unfold deltaGen
  rw [map_add, map_add, map_sum, map_sum, fockPair_tmul, toFock_gen, VertexAlgHom.map_vac]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, fockPair_tmul, VertexAlgHom.map_vac, hom_iter_T, toFock_gen, lamOf_level₃, e]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, fockPair_tmul, hom_iter_T, toFock_gen, toFock_gen, lamOf_level₃, e]

end Fock

/-! ### Detection in tensor products -/

/-- The images of the basis vectors of weight at most `N` in `N` bosons are linearly independent. -/
theorem toFock_basis_linearIndepOn (ε₁ ε₂ : Rˣ) (N : ℕ) :
    LinearIndepOn R (fun m => toFock ε₁ ε₂ N (basis m : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)))
      {m | wMonWeight m ≤ N} := by
  classical
  rw [linearIndepOn_iff']
  intro t g ht hg m hm
  have h1 : (∑ m ∈ t, g m • (basis m : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂))) = 0 := by
    refine toFock_eq_zero (fun m' hm' => ?_) ?_
    · by_contra h
      refine hm' ?_
      have h2 := map_sum (coeffLinear (R := R) (ε₁ := (ε₁ : R)) (ε₂ := (ε₂ : R))
        (ψ := N * level₃ ε₁ ε₂)) (fun m => g m • basis m) t
      have h3 := congrArg (fun f : WMonomial →₀ R => f m') h2
      rw [Finsupp.finsetSum_apply] at h3
      refine h3.trans (Finset.sum_eq_zero fun k hk => ?_)
      change g k * (Finsupp.single k (1 : R)) m' = 0
      rw [Finsupp.single_eq_of_ne, mul_zero]
      rintro rfl
      exact h (ht hk)
    · rw [map_sum]
      rw [← hg]
      exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
  exact linearIndependent_iff'.mp (basis (R := R) (ε₁ := (ε₁ : R)) (ε₂ := (ε₂ : R))
    (ψ := N * level₃ ε₁ ε₂)).linearIndependent t g h1 m hm

/-- Specialization of the four parameters in a tensor product. -/
def specPair (ε₁ ε₂ ψ χ : R) :
    W1Inf Par4 Par4.e₁ Par4.e₂ Par4.ψ ⊗[Par4] W1Inf Par4 Par4.e₁ Par4.e₂ Par4.χ
      →ₛₗ[par4Hom ε₁ ε₂ ψ χ] W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ :=
  TensorProduct.map
    (map (par4Hom ε₁ ε₂ ψ χ) (Par4.hom_e₁ _ _ _ _) (Par4.hom_e₂ _ _ _ _) (Par4.hom_ψ _ _ _ _))
    (map (par4Hom ε₁ ε₂ ψ χ) (Par4.hom_e₁ _ _ _ _) (Par4.hom_e₂ _ _ _ _) (Par4.hom_χ _ _ _ _))

theorem specPair_isVertexHom (ε₁ ε₂ ψ χ : R) : IsVertexHom (specPair ε₁ ε₂ ψ χ) :=
  (map_isVertexHom _ _ _ _).tensor (map_isVertexHom _ _ _ _)

/-- **Detection principle for tensor products** over `ℚ[ε₁, ε₂, ψ, χ]`. -/
theorem tensor_eq_zero_of_fock
    {x : W1Inf Par4 Par4.e₁ Par4.e₂ Par4.ψ ⊗[Par4] W1Inf Par4 Par4.e₁ Par4.e₂ Par4.χ}
    (h : ∀ (a b : ℚˣ) (N₁ N₂ : ℕ), fockPair a b N₁ N₂
      (specPair (a : ℚ) b (N₁ * level₃ a b) (N₂ * level₃ a b) x) = 0) : x = 0 := by
  classical
  let B := (basis (R := Par4) (ε₁ := Par4.e₁) (ε₂ := Par4.e₂) (ψ := Par4.ψ)).tensorProduct
    (basis (R := Par4) (ε₁ := Par4.e₁) (ε₂ := Par4.e₂) (ψ := Par4.χ))
  have hx : B.repr x = 0 := by
    refine Finsupp.ext fun i => ?_
    refine par4_eq_zero ((B.repr x).support.sup fun i => max (wMonWeight i.1) (wMonWeight i.2))
      fun a b N₁ N₂ hN₁ hN₂ => ?_
    by_cases hi : i ∈ (B.repr x).support
    swap
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
    have hle : ∀ j ∈ (B.repr x).support, wMonWeight j.1 ≤ N₁ ∧ wMonWeight j.2 ≤ N₂ := by
      intro j hj
      have := Finset.le_sup (f := fun i : WMonomial × WMonomial =>
        max (wMonWeight i.1) (wMonWeight i.2)) hj
      constructor
      · exact (le_max_left _ _).trans (this.trans hN₁)
      · exact (le_max_right _ _).trans (this.trans hN₂)
    have h1 := TensorProduct.LinearIndepOn.tmul_of_flat_left (toFock_basis_linearIndepOn a b N₁)
      (toFock_basis_linearIndepOn a b N₂)
    rw [linearIndepOn_iff'] at h1
    refine h1 (B.repr x).support (fun j => par4Hom (a : ℚ) b (N₁ * level₃ a b) (N₂ * level₃ a b)
      (B.repr x j)) (fun j hj => ⟨(hle j hj).1, (hle j hj).2⟩) ?_ i hi
    refine bosonJoin_injective N₁ N₂ (level₃ a b) ?_
    rw [map_zero, ← h a b N₁ N₂]
    conv_rhs => rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : B j = basis j.1 ⊗ₜ basis j.2 := Module.Basis.tensorProduct_apply' _ _ j
    rw [e, map_smulₛₗ (specPair _ _ _ _)]
    change _ = fockPair a b N₁ N₂ (_ • ((map _ _ _ _ (basis j.1)) ⊗ₜ (map _ _ _ _ (basis j.2))))
    rw [map_basis, map_basis, map_smul (fockPair a b N₁ N₂), fockPair_tmul, map_smul]
  exact B.repr.map_eq_zero_iff.mp hx

/-! ### The homomorphism -/

/-- If a homomorphism `φ` out of `W1Inf` and a homomorphism `Θ` out of `V` agree on the generators
and on a family `v` in `V`, then `Θ` maps both sides of the operator products of `v` to the same
vector. -/
theorem ope_image {ε₁ ε₂ ψ : R} {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    {S U : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup U] [Module S U]
    [VertexAlgebra S U] {Θ : V →ₛₗ[σ] U} (hΘ : IsVertexHom Θ) {φ : W1Inf R ε₁ ε₂ ψ →ₛₗ[σ] U}
    (hφ : IsVertexHom φ) {v : ℕ → V} (h : ∀ s, φ (gen ε₁ ε₂ ψ s) = Θ (v s)) (s t : ℕ) (n : ℤ) :
    Θ (prod (𝕜 := R) n (v s) (v t)) =
      Θ ((prod (𝕜 := R) n (gen ε₁ ε₂ ψ s) (gen ε₁ ε₂ ψ t)).coeff.sum
        fun m c => c • derivWord R v (wMonList m)) := by
  rw [hΘ.map_prod, ← h, ← h, ← hφ.map_prod]
  conv_lhs => rw [eq_sum_basis (prod (𝕜 := R) n (gen ε₁ ε₂ ψ s) (gen ε₁ ε₂ ψ t)), map_sum]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smulₛₗ, map_smulₛₗ, basis_eq_derivWord, hφ.map_derivWord, hΘ.map_derivWord, funext h]

theorem deltaGen_satisfiesOPE_univ : SatisfiesOPE Par4.e₁ Par4.e₂ (Par4.ψ + Par4.χ)
    (deltaGen Par4.e₁ Par4.e₂ Par4.ψ Par4.χ) := by
  intro s t n
  rw [← sub_eq_zero]
  refine tensor_eq_zero_of_fock fun a b N₁ N₂ => ?_
  rw [map_sub, map_sub, sub_eq_zero]
  have hlev : par4Hom (a : ℚ) b (N₁ * level₃ a b) (N₂ * level₃ a b) (Par4.ψ + Par4.χ) =
      ((N₁ + N₂ : ℕ) : ℚ) * level₃ a b := by
    rw [map_add, Par4.hom_ψ, Par4.hom_χ]; push_cast; ring
  -- the realization of `W1Inf` at level `ψ + χ`
  let φ : W1Inf Par4 Par4.e₁ Par4.e₂ (Par4.ψ + Par4.χ)
      →ₛₗ[par4Hom (a : ℚ) b (N₁ * level₃ a b) (N₂ * level₃ a b)]
      MultiHeisenbergVOA ℚ (N₁ + N₂) (level₃ a b) :=
    (toFock a b (N₁ + N₂)).toLinearMap ∘ₛₗ map _ (Par4.hom_e₁ _ _ _ _) (Par4.hom_e₂ _ _ _ _) hlev
  have hφ : IsVertexHom φ := (isVertexHom_of_hom _).comp (map_isVertexHom _ _ _ _)
  let Θ : W1Inf Par4 Par4.e₁ Par4.e₂ Par4.ψ ⊗[Par4] W1Inf Par4 Par4.e₁ Par4.e₂ Par4.χ
      →ₛₗ[par4Hom (a : ℚ) b (N₁ * level₃ a b) (N₂ * level₃ a b)]
      MultiHeisenbergVOA ℚ (N₁ + N₂) (level₃ a b) :=
    (fockPair a b N₁ N₂).toLinearMap ∘ₛₗ specPair _ _ _ _
  have hΘ : IsVertexHom Θ := (isVertexHom_of_hom _).comp (specPair_isVertexHom _ _ _ _)
  refine ope_image hΘ hφ (fun s => ?_) s t n
  change toFock a b (N₁ + N₂) (map _ _ _ _ (gen _ _ _ s)) =
    fockPair a b N₁ N₂ (specPair _ _ _ _ (deltaGen _ _ _ _ s))
  unfold specPair
  rw [map_gen, map_deltaGen, toFock_gen, fockPair_deltaGen]

theorem deltaGen_satisfiesOPE (ε₁ ε₂ ψ χ : R) :
    SatisfiesOPE ε₁ ε₂ (ψ + χ) (deltaGen ε₁ ε₂ ψ χ) := by
  let D := lift _ deltaGen_satisfiesOPE_univ
  have h2 : IsVertexHom ((specPair ε₁ ε₂ ψ χ) ∘ₛₗ D.toLinearMap) :=
    (specPair_isVertexHom ε₁ ε₂ ψ χ).comp (isVertexHom_of_hom D)
  have h := satisfiesOPE_of_semilinear (Par4.hom_e₁ ε₁ ε₂ ψ χ) (Par4.hom_e₂ ε₁ ε₂ ψ χ)
    (show par4Hom ε₁ ε₂ ψ χ (Par4.ψ + Par4.χ) = ψ + χ by rw [map_add, Par4.hom_ψ, Par4.hom_χ]) h2
  have e : (fun s => ((specPair ε₁ ε₂ ψ χ) ∘ₛₗ D.toLinearMap)
      (gen Par4.e₁ Par4.e₂ (Par4.ψ + Par4.χ) s)) = deltaGen ε₁ ε₂ ψ χ := by
    funext s
    change specPair ε₁ ε₂ ψ χ (D (gen Par4.e₁ Par4.e₂ (Par4.ψ + Par4.χ) s)) = _
    rw [lift_gen]
    unfold specPair
    rw [map_deltaGen]
  rwa [e] at h

/-- **The coproduct** `W_{1+∞}(ψ + χ) → W_{1+∞}(ψ) ⊗ W_{1+∞}(χ)`, over every base ring. -/
def coprod (ε₁ ε₂ ψ χ : R) : VertexAlgHom R (W1Inf R ε₁ ε₂ (ψ + χ))
    (W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) := lift _ (deltaGen_satisfiesOPE ε₁ ε₂ ψ χ)

@[simp] theorem coprod_gen (ε₁ ε₂ ψ χ : R) (s : ℕ) :
    coprod ε₁ ε₂ ψ χ (gen ε₁ ε₂ (ψ + χ) s) = deltaGen ε₁ ε₂ ψ χ s := lift_gen _ _ _

end W1Inf

end W1Infinity
