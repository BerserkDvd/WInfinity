module

public import W1Infinity.Boxes.Corners.CornerWeights
public import W1Infinity.Yangian.Level.ZeroModes

import W1Infinity.Boxes.Annihilators.Interpolation
import W1Infinity.Boxes.TensorProducts.TensorAnnihilator
import W1Infinity.Yangian.Level.LevelTwo

/-!
# The highest weights of the corner algebras as solutions of polynomial equations

Let `K` be a field that contains `ℚ`, let `ε₁`, `ε₂` be linearly independent over `ℚ`, let `N` be a box, and let
`σ₃ψ = -h_N`. The ideal `I_N = boxIdeal hε ψ N` is the kernel of the homomorphism from `W_{1+∞}` to `Y_{N₁N₂N₃}`
(`ker_corner`). So the modules of `Y_{N₁N₂N₃}` are the modules of `W_{1+∞}` on which `I_N` acts by zero. The zero mode
of a homogeneous state `x ∈ W_{1+∞}` acts on a highest weight vector with the weights `ω` by the value of a polynomial
`P_x` at `ω` (`zeroModePoly`). For other states `P_x` is defined by linearity.

* `boxIdeal_le_annihilator_iff_zeroMode`: the irreducible module with the weights `ω` is a module of `Y_{N₁N₂N₃}` if
  and only if `P_x(ω) = 0` for all `x ∈ I_N`.
* `exists_zeroModePoly_eq_iff`: let one of the numbers `N₁`, `N₂`, `N₃` be zero. A polynomial `G` in the weights is
  one of the polynomials `P_x`, `x ∈ I_N`, if and only if it vanishes at the weights of all functions of `N₁`, `N₂`,
  `N₃` bosons. These are the functions `ψ(u) = ∏ (u - z - εᵢ)/(u - z)` with `N₁`, `N₂`, `N₃` factors of the three kinds
  and with arbitrary positions `z ∈ K`.

Let `K` be algebraically closed. Then the first statement and the classification of the modules
(`boxIdeal_le_annihilator_iff`) say for all `N` that the common zeros of the polynomials `P_x`, `x ∈ I_N`, are exactly
the weights of the functions of `N₁`, `N₂`, `N₃` bosons. For `N₁, N₂, N₃ ≠ 0` it is not decided here whether the `P_x`
are all polynomials that vanish at these weights.

*Remark on Zhu's algebra, which is not defined in Lean.* The zero modes act on highest weight vectors through Zhu's
algebra, so `x ↦ P_x` induces a homomorphism from Zhu's algebra of `W_{1+∞}` to the algebra of the polynomials in the
weights. It is bijective, because Zhu's algebra is spanned by the ordered monomials in the classes of the generators
`u_{s+1}`, and these classes are mapped to the variables `ω_s`. Zhu's algebra of `Y_{N₁N₂N₃}` is the quotient by the
polynomials `P_x`, `x ∈ I_N`. If one of the numbers `N₁`, `N₂`, `N₃` is zero, the second statement determines it: it is
the algebra of the polynomials in the coefficients of `∏ (u - z - εᵢ)/(u - z)`, regarded as functions of the positions
`z`. For Zhu's algebra of the universal `W_∞` see A. Linshaw, arXiv:1710.02275, Theorem 5.4.

*Proof of the first statement.* Let `M` be the irreducible module, `v` its highest weight vector, and `L₀v = cv`. Then
`M` is the sum of the eigenspaces of `L₀` for `c, c + 1, c + 2, …`. The vectors in the eigenspace for `c + n` are called
vectors of degree `n`. If `b` is a state of weight `d`, then `b₍ₖ₎` raises the degree by `d - 1 - k`, and `b₍ₖ₎v = 0` if
this number is negative.

If `I_N` annihilates `M`, then the zero modes of its elements annihilate `v`. Conversely, let `P_x(ω) = 0` for all
`x ∈ I_N`. Let `φ` be a functional on `M` with `φ(v) ≠ 0` that vanishes on the vectors of positive degree. Let `x ∈ I_N`
and `b` be homogeneous states. It is enough to consider such `x`, because `I_N` is spanned by states of plane
partitions.

1. If `b₍ₖ₎` does not lower the degree, then `φ(b₍ₖ₎x₍ₙ₎v) = 0`. For if `x₍ₙ₎` raises the degree, then the vector has
   positive degree. Otherwise `x₍ₙ₎v = 0`. For the zero mode this is the assumption. In particular `φ(x₍ₙ₎v) = 0` for
   all `n`, because one can take `b = |0⟩` and `k = -1`.
2. For all `n` and `k` one has `φ(x₍ₙ₎b₍ₖ₎v) = 0`. If `b₍ₖ₎` lowers the degree, then `b₍ₖ₎v = 0`. Otherwise use the
   commutator formula: `b₍ₖ₎x₍ₙ₎v - x₍ₙ₎b₍ₖ₎v` is a combination of vectors `(b₍ⱼ₎x)₍ₘ₎v`. Since `b₍ⱼ₎x ∈ I_N`, the
   functional `φ` annihilates all terms by the first step.
3. The vectors `b₍ₖ₎v` span `M`. So `φ(x₍ₙ₎w) = 0` for all `w ∈ M` and all `n`. Therefore `x` annihilates `M`
   (`VertexModule.mem_annihilator_of_apply_eq_zero`).

*Proof of the second statement.* The ideal `I_N` annihilates the Fock modules of `N₁`, `N₂`, `N₃` bosons
(`exists_fock`). So the polynomials `P_x`, `x ∈ I_N`, vanish at the weights of their functions. This is true for all
`N`. For the converse let `Nᵢ = 0`. By the interpolation theorem `exists_zeroModePoly_eq_of_forall_leg` a polynomial is
one of the `P_x`, `x ∈ I_N`, if it vanishes at the weights of the modules with one leg in the direction `i` that does
not contain `N`. These modules have functions of `N₁`, `N₂`, `N₃` bosons (`exists_hasZerosPoles_legsSeq`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions

open VertexModule (IsIrreducible annihilator act)
open MvPolynomial (eval)

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {N : Box}

/-- A linear map vanishes on the ideal of the box `N` if it vanishes on the states of the plane partitions that contain
`N`. -/
theorem apply_eq_zero_of_mem_boxIdeal {A : Type*} [AddCommGroup A] [Module K A] {f : W1Inf K ε₁ ε₂ ψ →ₗ[K] A}
    (h : ∀ π : PlanePartition, N ∈ π.boxes → f (boxState hε ψ π) = 0) : ∀ x ∈ boxIdeal hε ψ N, f x = 0 :=
  (Submodule.span_le (p := LinearMap.ker f)).mpr (by rintro _ ⟨π, hπ, rfl⟩; exact h π hπ)

variable {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {ω : ℕ → K} {v : M}

/-- If the ideal of the box `N` annihilates a module with a highest weight vector `v ≠ 0`, then the zero modes of its
elements annihilate `v`. The module need not be irreducible. -/
theorem zeroMode_eq_zero_of_boxIdeal_le (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)
    (h : boxIdeal hε ψ N ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) M) : ∀ x ∈ boxIdeal hε ψ N, zeroMode ε₁ ε₂ ψ ω x = 0 :=
  apply_eq_zero_of_mem_boxIdeal hε fun _ hπ => boxValue_eq_zero_of_boxIdeal_le hε hv hv0 h hπ

/-- **The highest weights of a corner algebra are the solutions of polynomial equations.** Let `σ₃ψ = -h_N`, and let
`v ≠ 0` be a highest weight vector with the weights `ω` in an irreducible module. The ideal of the box `N` annihilates
the module if and only if the zero modes of its elements annihilate `v`, that is if `P_x(ω) = 0` for all `x` in the
ideal. -/
theorem boxIdeal_le_annihilator_iff_zeroMode (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0)
    (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) :
    boxIdeal hε ψ N ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) M ↔ ∀ x ∈ boxIdeal hε ψ N, zeroMode ε₁ ε₂ ψ ω x = 0 := by
  refine ⟨zeroMode_eq_zero_of_boxIdeal_le hε hv hv0, fun h => ?_⟩
  have hM' := hM.generated_eq_top hv0
  obtain ⟨φ, hφ0, hφ⟩ := hv.exists_functional hv0
  obtain ⟨c, hc⟩ := hv.exists_modeL_zero
  -- `φ(b₍ₖ₎x₍ₙ₎v) = 0` for the states `x` of the ideal, if `b₍ₖ₎` raises the degree by `m ≥ 0`
  have h1 : ∀ π : PlanePartition, N ∈ π.boxes → ∀ {d : ℤ} {b : W1Inf K ε₁ ε₂ ψ}, b ∈ wt K ε₁ ε₂ ψ d → ∀ m n : ℤ,
      0 ≤ m → φ (act (R := K) (d - 1 - m) b (act (R := K) (π.size - 1 - n) (boxState hε ψ π) v)) = 0 :=
    fun π hπ d b hb m n hm => by
      have hx := boxState_mem_wt hε ψ π
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · rw [HighestModule.act_eq_zero hv.raise hx (by omega), map_zero, map_zero]
      · rw [sub_zero, hv.act_eq_zeroMode_smul hx, h _ ((boxState_mem_boxIdeal hε).mpr hπ), zero_smul, map_zero,
          map_zero]
      · -- the vector has the degree `n + m > 0`
        obtain ⟨k, hk⟩ : ∃ k : ℕ, n + m = (k + 1 : ℕ) := ⟨(n + m - 1).toNat, by omega⟩
        refine hφ k ?_
        rw [hv.raised_eq_eigenspace hc hM', Module.End.mem_eigenspace_iff, modeL_zero_act (modeL_zero_act hc hx n) hb m,
          add_assoc, ← Int.cast_add, hk, Int.cast_natCast]
  -- the case `b = |0⟩`
  have h2 : ∀ n : ℤ, ∀ x ∈ boxIdeal hε ψ N, φ (act (R := K) n x v) = 0 := fun n =>
    apply_eq_zero_of_mem_boxIdeal hε (f := VertexModule.matrixCoeff φ v n) fun π hπ => by
      have h3 := h1 π hπ vac_mem_wt 0 (π.size - 1 - n) le_rfl
      rwa [sub_zero, zero_sub, VertexModule.vac_neg_one, sub_sub_cancel] at h3
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨π, hπ, rfl⟩
  refine VertexModule.mem_annihilator_of_apply_eq_zero hM (φ := φ) (by rintro rfl; exact hφ0 rfl) fun n w => ?_
  -- it is enough to consider the vectors `w = b₍ₖ₎v`
  suffices h3 : VertexModule.generated K (W1Inf K ε₁ ε₂ ψ) v ≤
      LinearMap.ker (φ ∘ₗ act (R := K) n (boxState hε ψ π)) from h3 (hM' ▸ Submodule.mem_top)
  refine IrreducibleModule.generated_le_of_wt fun d m b hb => ?_
  change φ (act (R := K) n (boxState hε ψ π) (act (R := K) (d - 1 - m) b v)) = 0
  rcases lt_or_ge m 0 with hm | hm
  · rw [HighestModule.act_eq_zero hv.raise hb (by omega), map_zero, map_zero]
  · -- the commutator of `b₍ₖ₎` and `x₍ₙ₎` is a combination of modes of the states `b₍ⱼ₎x` of the ideal
    have h4 := congrArg φ (VertexModule.comm_formula (R := K) b (boxState hε ψ π) v (d - 1 - m) n)
    rw [map_add, LinearMap.mem_ker.mp (finiteSum_mem (LinearMap.ker φ) fun j => Submodule.smul_mem _ _
      (h2 _ _ (isIdeal_boxIdeal hε hψ b j _ ((boxState_mem_boxIdeal hε).mpr hπ)))), add_zero] at h4
    rw [← h4]
    simpa using h1 π hπ hb m (π.size - 1 - n) hm

/-- **The polynomials of the kernel.** Let one of the coordinates of `N` be zero, and let `σ₃ψ = -h_N`. A polynomial `G`
in the weights is the polynomial `P_x` of the zero mode of an element `x` of the ideal of the box `N` if and only if it
vanishes at the weights of all functions `∏ (u - z - εᵢ)/(u - z)` with `N₁`, `N₂`, `N₃` factors of the three kinds. -/
theorem exists_zeroModePoly_eq_iff (hN : ∃ i, N i = 0) (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0)
    {G : MvPolynomial ℕ K} : (∃ x ∈ boxIdeal hε ψ N, zeroModePoly ε₁ ε₂ ψ x = G) ↔
      ∀ ω, N ∈ bosonNumbers ε₁ ε₂ (highestPsi ε₁ ε₂ ψ ω) → eval ω G = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩ ω ⟨l, rfl, hl⟩
    -- the ideal annihilates the Fock module with this function
    obtain ⟨F, hF, hF'⟩ := exists_fock hε l hψ
    obtain rfl : F.weights = ω := highestPsi_injective ε₁ ε₂ ψ (hF.unique (sigma₃_ne_zero_of_independent hε) hl)
    rw [← zeroMode_apply]
    exact zeroMode_eq_zero_of_boxIdeal_le hε F.isHighestWeight F.vector_ne_zero hF' x hx
  · intro hG
    obtain ⟨i, hi⟩ := hN
    refine exists_zeroModePoly_eq_of_forall_leg hε hi fun D hD => hG _ ?_
    rw [highestPsi_legWeights hε]
    exact exists_hasZerosPoles_legsSeq hε (mt mem_legs_oneLeg.mp hD) hψ

end W1Infinity.W1Inf
