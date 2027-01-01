module

public import W1Infinity.KacDeterminant.Leading
public import W1Infinity.Boxes.Corners.CornerQuotients

import W1Infinity.KacDeterminant.GenericRoots
import W1Infinity.WInftySimple

/-!
# Null vectors of `W_{1+∞}` at all parameters with `σ₃ ≠ 0`

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂`, `ε₃ = -ε₁ - ε₂` be different from zero, that is
`σ₃ = ε₁ε₂ε₃ ≠ 0`. No condition on `Ψ = -ε₂/ε₁` is assumed: it may be rational. For a box `b` let
`h_b = b₁ε₁ + b₂ε₂ + b₃ε₃`.

* `exists_mem_rad_ne_zero_iff`: **`W_{1+∞}` has a nonzero null vector if and only if `σ₃ψ + h_b = 0` for a box `b`.**
* `isSimple_iff_of_sigma₃_ne_zero`: so `W_{1+∞}` is simple if and only if there is no such box.
* `rad_inf_wt_eq_bot_iff`: **the weights of the null vectors.** There is a nonzero null vector of weight `n` if and only
  if `n ≥ (b₁+1)(b₂+1)(b₃+1)` for a box `b` with `σ₃ψ + h_b = 0`. So the lowest weight of a null vector is the smallest
  number `(b₁+1)(b₂+1)(b₃+1)` for these boxes, and there are null vectors in all higher weights.
* `wInfty_isSimple_iff`: the same criterion for `W_∞`, at invertible `ψ`. A null vector of `W_{1+∞}` of the lowest
  weight commutes with the current `J` (`mem_wInfty_of_mem_rad`), so it is a null vector of `W_∞`.
* `exists_hom_yAlgebra_simpleQuotient`: at every level and for every `Ψ`, the simple quotient of `W_{1+∞}` is a quotient
  of each corner algebra `Y_{N₁N₂N₃}` of this level, by a homomorphism that maps `u_s` to `u_s`. So all corner algebras
  through one point have the simple quotient of `W_{1+∞}` as a quotient.

*Proof.* Evaluate the splitting `σ₃^{|S|} D_n = lc_ψ(D_n) ∏_{b ∈ S} (σ₃ψ + h_b)` (`exists_sigma₃_pow_mul_vacDet`) at the
parameters. The factor `σ₃^{|S|}` is not zero, and neither is the leading coefficient, which is a nonzero rational
number times a power of `σ₃` (`paramHom_lcPsi_vacDet_ne_zero`). So `D_n` vanishes at the parameters if and only if
`σ₃ψ + h_b = 0` for a box `b ∈ S`. By exactness (`rad_inf_wt_eq_bot_iff_vacDet`) this is the condition for null vectors
of weight `n`. The multiset `S` consists of the boxes with a zero coordinate and `(b₁+1)(b₂+1)(b₃+1) ≤ n`, and every box
lies above a box of this kind with the same weight (`Box.exists_zero_add`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions VertexSuperAlgebra

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}

/-! ### The zeros of the vacuum Kac determinant -/

/-- **The zeros of the vacuum Kac determinant.** At a point with `σ₃ ≠ 0` the value of `D_d` is zero if and only if
`σ₃ψ + h_b = 0` for a box `b` with a zero coordinate and `(b₁+1)(b₂+1)(b₃+1) ≤ d`. -/
theorem paramHom_vacDet_eq_zero_iff (h : sigma₃ ε₁ ε₂ ≠ 0) (d : ℕ) :
    paramHom ε₁ ε₂ ψ (vacDet d) = 0 ↔
      ∃ b : Box, (∃ i, b i = 0) ∧ (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ d ∧
        sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 := by
  obtain ⟨S, hS, hS', hD⟩ := exists_sigma₃_pow_mul_vacDet d
  -- the splitting at the parameters
  have hD' := congrArg (paramHom ε₁ ε₂ ψ) hD
  rw [map_mul, map_mul, map_pow, map_multiset_prod, Multiset.map_map, map_sigma₃, paramHom_e₁,
    paramHom_e₂] at hD'
  have hf : ∀ b ∈ S, (paramHom ε₁ ε₂ ψ ∘ fun b => sigma₃ Par.e₁ Par.e₂ * Par.ψ + boxWeight Par.e₁ Par.e₂ b) b =
      sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b := fun b _ => by
    simp only [Function.comp_apply, map_add, map_mul, map_sigma₃, map_boxWeight, paramHom_e₁, paramHom_e₂,
      paramHom_ψ]
  rw [Multiset.map_congr rfl hf] at hD'
  have hlc := paramHom_lcPsi_vacDet_ne_zero h ψ d
  constructor
  · intro h0
    rw [h0, mul_zero, eq_comm, mul_eq_zero, or_iff_right hlc, Multiset.prod_eq_zero_iff,
      Multiset.mem_map] at hD'
    obtain ⟨b, hb, hb0⟩ := hD'
    exact ⟨b, (hS b hb).1, (hS b hb).2, hb0⟩
  · rintro ⟨b, h0, hvol, hb⟩
    have hprod : (S.map fun b => sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨b, hS' b h0 hvol, hb⟩)
    rw [hprod, mul_zero] at hD'
    exact (mul_eq_zero.mp hD').resolve_left (pow_ne_zero _ h)

/-! ### Null vectors -/

/-- **The weights of the null vectors.** Let `σ₃ ≠ 0`. There is no nonzero null vector of weight `n` if and only if
`n < (b₁+1)(b₂+1)(b₃+1)` for all boxes `b` with `σ₃ψ + h_b = 0`. -/
theorem rad_inf_wt_eq_bot_iff (h : sigma₃ ε₁ ε₂ ≠ 0) (n : ℕ) :
    rad (vacCoeff K ε₁ ε₂ ψ) ⊓ wt K ε₁ ε₂ ψ n = ⊥ ↔
      ∀ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 → n < (b 0 + 1) * (b 1 + 1) * (b 2 + 1) := by
  rw [rad_inf_wt_eq_bot_iff_vacDet, Ne, paramHom_vacDet_eq_zero_iff h]
  constructor
  · intro hno b hb
    -- the box with a zero coordinate below `b` has the same weight and a smaller cuboid
    obtain ⟨b₀, k, h0, rfl⟩ := Box.exists_zero_add b
    by_contra hlt
    push Not at hlt
    exact hno ⟨b₀, h0, (Box.cuboid_size_le fun i => Nat.le_add_right (b₀ i) k).trans hlt,
      by rwa [boxWeight_add_const] at hb⟩
  · rintro hall ⟨b, _, hvol, hb⟩
    exact absurd hvol (not_le.mpr (hall b hb))

/-- **The levels with null vectors.** Let `σ₃ ≠ 0`. Then `W_{1+∞}` has a nonzero null vector if and only if
`σ₃ψ + h_b = 0` for a box `b`, that is, if `-σ₃ψ = N₁ε₁ + N₂ε₂ + N₃ε₃` with `N₁, N₂, N₃ ≥ 0`. -/
theorem exists_mem_rad_ne_zero_iff (h : sigma₃ ε₁ ε₂ ≠ 0) :
    (∃ x ∈ rad (vacCoeff K ε₁ ε₂ ψ), x ≠ 0) ↔ ∃ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 := by
  constructor
  · rintro ⟨x, hx, hx0⟩
    by_contra hno
    push Not at hno
    -- there are no nonzero null vectors of any weight
    exact hx0 (eq_zero_of_mem_rad_of_forall_wt hx fun n =>
      (rad_inf_wt_eq_bot_iff h n).mpr fun b hb => absurd hb (hno b))
  · rintro ⟨b, hb⟩
    obtain ⟨b₀, k, h0, rfl⟩ := Box.exists_zero_add b
    rw [boxWeight_add_const] at hb
    have hne : rad (vacCoeff K ε₁ ε₂ ψ) ⊓ wt K ε₁ ε₂ ψ ((b₀ 0 + 1) * (b₀ 1 + 1) * (b₀ 2 + 1) : ℕ) ≠ ⊥ :=
      fun hbot => lt_irrefl _ ((rad_inf_wt_eq_bot_iff h _).mp hbot b₀ hb)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨x, hx.1, hx0⟩

/-- **`W_{1+∞}` is simple if and only if `σ₃ψ + h_b ≠ 0` for all boxes `b`**, for all parameters with `σ₃ ≠ 0`. This
extends `isSimple_iff_forall_boxWeight` from linearly independent `ε₁, ε₂` to all nonzero `ε₁, ε₂, ε₃`. -/
theorem isSimple_iff_of_sigma₃_ne_zero (h : sigma₃ ε₁ ε₂ ≠ 0) :
    IsSimple K ε₁ ε₂ ψ ↔ ∀ b : Box, sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0 := by
  rw [isSimple_iff]
  constructor
  · intro h0 b hb
    obtain ⟨x, hx, hx0⟩ := (exists_mem_rad_ne_zero_iff h).mpr ⟨b, hb⟩
    exact hx0 (h0 x hx)
  · intro hall x hx
    by_contra hx0
    obtain ⟨b, hb⟩ := (exists_mem_rad_ne_zero_iff h).mp ⟨x, hx, hx0⟩
    exact hall b hb

/-! ### `W_∞` -/

section WInfty

variable {ψ : Kˣ}

/-- **A null vector of the lowest weight commutes with the current `J`.** If `x` is a null vector of weight `d` and
there are no nonzero null vectors of smaller weight, then `J₍ₙ₎x = 0` for all `n ≥ 0`, so `x` lies in `W_∞`. -/
theorem mem_wInfty_of_mem_rad {d : ℕ} {x : W1Inf K ε₁ ε₂ (ψ : K)} (hx : x ∈ rad (vacCoeff K ε₁ ε₂ (ψ : K)))
    (hxd : x ∈ wt K ε₁ ε₂ (ψ : K) d)
    (hlow : ∀ n < d, rad (vacCoeff K ε₁ ε₂ (ψ : K)) ⊓ wt K ε₁ ε₂ (ψ : K) n = ⊥) :
    x ∈ (wInfty ε₁ ε₂ ψ).carrier := by
  refine mem_commutantOf.mpr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using current_zero ε₁ ε₂ (ψ : K) x
  -- `J₍ₙ₎x` is a null vector of weight `d - n`
  have hr := prod_mem_rad_left hx (J ε₁ ε₂ (ψ : K)) n
  have hw := prod_mem_wt J_mem_wt hxd (n : ℤ)
  rcases lt_or_ge d n with hlt | hge
  · exact eq_zero_of_wt_neg (by omega) hw
  · rw [show (1 : ℤ) + d - n - 1 = ((d - n : ℕ) : ℤ) by omega] at hw
    have hm : prod (𝕜 := K) (n : ℤ) (J ε₁ ε₂ (ψ : K)) x ∈
        rad (vacCoeff K ε₁ ε₂ (ψ : K)) ⊓ wt K ε₁ ε₂ (ψ : K) (d - n : ℕ) := ⟨hr, hw⟩
    rw [hlow (d - n) (by omega)] at hm
    exact (Submodule.mem_bot K).mp hm

/-- **`W_∞` is simple if and only if `σ₃ψ + h_b ≠ 0` for all boxes `b`**, for invertible `ψ` and `σ₃ ≠ 0`. -/
theorem wInfty_isSimple_iff (h : sigma₃ ε₁ ε₂ ≠ 0) :
    IsSimpleVertexAlgebra K (wInfty ε₁ ε₂ ψ).carrier ↔
      ∀ b : Box, sigma₃ ε₁ ε₂ * (ψ : K) + boxWeight ε₁ ε₂ b ≠ 0 := by
  classical
  constructor
  · intro hs b hb
    -- a nonzero null vector of the lowest weight
    have hex : ∃ n : ℕ, rad (vacCoeff K ε₁ ε₂ (ψ : K)) ⊓ wt K ε₁ ε₂ (ψ : K) n ≠ ⊥ :=
      ⟨(b 0 + 1) * (b 1 + 1) * (b 2 + 1), fun hbot => lt_irrefl _ ((rad_inf_wt_eq_bot_iff h _).mp hbot b hb)⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Nat.find_spec hex)
    have hxW := mem_wInfty_of_mem_rad hx.1 hx.2 fun n hn => by
      by_contra hne
      exact Nat.find_min hex hn hne
    -- the null vectors of `W_∞` form an ideal that is neither zero nor everything
    rcases hs (rad (vacCoeffW ε₁ ε₂ ψ)) (fun a n y hy => prod_mem_rad_left hy a n) with hbot | htop
    · have hy : (⟨x, hxW⟩ : (wInfty ε₁ ε₂ ψ).carrier) ∈ rad (vacCoeffW ε₁ ε₂ ψ) := fun c n => hx.1 c.1 n
      rw [hbot, Submodule.mem_bot] at hy
      exact hx0 (congrArg Subtype.val hy)
    · have hv : vac (𝕜 := K) ∈ rad (vacCoeffW ε₁ ε₂ ψ) := by
        rw [htop]
        exact Submodule.mem_top
      have h1 : vacCoeffW ε₁ ε₂ ψ (vac (𝕜 := K)) = 0 := apply_eq_zero_of_mem_rad hv
      have h2 : vacCoeffW ε₁ ε₂ ψ (vac (𝕜 := K)) = 1 := vacCoeff_vac
      exact one_ne_zero (h2.symm.trans h1)
  · intro hall
    refine fun I hI => wInfty_simple (fun x hx => ?_) I hI
    by_contra hx0
    obtain ⟨b, hb⟩ := (exists_mem_rad_ne_zero_iff h).mp ⟨x, hx, hx0⟩
    exact hall b hb

end WInfty

/-! ### Corner algebras -/

section Corner

variable {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0) (N₁ N₂ N₃ : ℕ)

/-- The kernel of the homomorphism onto a corner algebra consists of null vectors, at every level. -/
theorem ker_toY_le_rad :
    LinearMap.ker (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap ≤
      rad (vacCoeff K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃)) :=
  (isIdeal_ker (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃)).le_rad (vac_notMem_ker (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃))

/-- **The simple quotient of `W_{1+∞}` is a quotient of every corner algebra of the same level**, by a homomorphism that
maps `u_s` to `u_s`. No condition on `ε₂/ε₁` is needed. -/
theorem exists_hom_yAlgebra_simpleQuotient :
    ∃ f : VertexAlgHom K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃)
        (SimpleQuotient K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃)),
      Function.Surjective f ∧ ∀ x, f (toY ε₁ ε₂ ε₃ h N₁ N₂ N₃ x) = toSimpleQuotient K _ _ _ x := by
  obtain ⟨f, hf⟩ := exists_hom_of_ker_le (toY_surjective ε₁ ε₂ ε₃ h N₁ N₂ N₃)
    (χ := toSimpleQuotient K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃))
    fun x hx => LinearMap.mem_ker.mpr ((VertexIdeal.quot_eq_zero _).mpr (ker_toY_le_rad h N₁ N₂ N₃ hx))
  refine ⟨f, fun y => ?_, hf⟩
  obtain ⟨x, rfl⟩ := VertexIdeal.quot_surjective _ y
  exact ⟨toY ε₁ ε₂ ε₃ h N₁ N₂ N₃ x, hf x⟩

end Corner

end W1Infinity.W1Inf
