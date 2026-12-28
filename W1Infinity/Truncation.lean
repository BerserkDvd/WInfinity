module

public import W1Infinity.FreeBosons
public import W1Infinity.VertexAlgebra.BosonEquiv

import Mathlib.Tactic.NormNum

/-!
# The kernel of the free-field realization: the algebra `W_N`

At `ψ = N φ`, `φ = -1/(ε₁ε₂)`, the generators `u_s` with `s > N` map to zero in `N` free bosons
(`toFock_gen_eq_zero`), and the kernel of `toFock` is spanned by the basis monomials that contain
such a generator (`toFock_eq_zero_iff`). Hence the image, which is the algebra `W_N` including its
`U(1)` current, has a basis of ordered monomials in the fields `u₁, …, u_N` and their derivatives
(`wN_linearIndependent`), and the first vector of the kernel has conformal weight `N + 1`.

The homomorphism `toFiniteMiura` is onto the finite algebra in the normalization of
Gaiotto–Rapčák–Zhou (arXiv:2309.16929, §3). Changing the current normalization by `ε₂` recovers `toFock`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : Rˣ) (N : ℕ)

theorem miura_eq_zero {s : ℕ} (hs : N < s) :
    miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N s = 0 := by
  rw [← scaleBoson_miuraU_eq, MultiHeisenbergVOA.miuraU_eq_zero_of_lt _ _ _ hs, map_zero, smul_zero]

/-- The generators of spin larger than `N` vanish in `N` free bosons. -/
theorem toFock_gen_eq_zero {s : ℕ} (hs : N ≤ s) : toFock ε₁ ε₂ N (gen (ε₁ : R) ε₂ _ s) = 0 := by
  rw [toFock_gen, miura_eq_zero ε₁ ε₂ N (by omega)]

theorem toFock_basis_eq_zero {m : WMonomial} (hm : ¬ inFilt N m) :
    toFock ε₁ ε₂ N (basis m : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) = 0 := by
  unfold inFilt at hm
  push Not at hm
  obtain ⟨p, hp, hpN⟩ := hm
  have hl : p ∈ wMonList m := by
    rw [← List.count_pos_iff, count_wMonList]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [basis_eq_derivWord]
  refine ((isVertexHom_of_hom (toFock ε₁ ε₂ N)).map_derivWord
    (gen (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂)) (wMonList m)).trans ?_
  generalize wMonList m = l at hl
  have hT : ∀ r : ℕ, ((T (𝕜 := R))^[r]) (0 : MultiHeisenbergVOA R N (level₃ ε₁ ε₂)) = 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]
  induction l with
  | nil => exact absurd hl List.not_mem_nil
  | cons x l ih =>
    rw [derivWord_cons]
    rcases List.mem_cons.mp hl with h | h
    · have h0 : (toFock ε₁ ε₂ N).toLinearMap (gen (ε₁ : R) ε₂ (N * level₃ ε₁ ε₂) x.1) = 0 :=
        toFock_gen_eq_zero ε₁ ε₂ N (h ▸ hpN)
      rw [h0, hT, map_zero, LinearMap.zero_apply]
    · rw [ih h, map_zero]

/-- The images of the monomials in `u₁, …, u_N` and their derivatives are linearly independent. -/
theorem wN_linearIndependent : LinearIndependent R fun m : {m : WMonomial // inFilt N m} =>
    toFock ε₁ ε₂ N (basis m.1 : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) := by
  classical
  rw [linearIndependent_iff']
  intro t g hg m hm
  have h1 : scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂)
      (∑ m ∈ t, (g m * monUnit ε₁ ε₂ m.1) • evalMiuraPBW (alphaOf ε₁ ε₂) N m.1) = 0 := by
    rw [← hg, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [toFock_basis, mul_smul, map_smul]
  have h2 := scaleBoson_injective ε₂ _ _ (h1.trans (map_zero _).symm)
  have h3 := linearIndependent_iff'.mp (evalMiuraPBW_linearIndependent_general (alphaOf ε₁ ε₂) N) t
    (fun m => g m * monUnit ε₁ ε₂ m.1) h2 m hm
  simpa using h3

/-- **The kernel of the free-field realization** is spanned by the monomials that contain a
generator of spin larger than `N`. -/
theorem toFock_eq_zero_iff (x : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) :
    toFock ε₁ ε₂ N x = 0 ↔ ∀ m, inFilt N m → x.coeff m = 0 := by
  classical
  have hsplit : toFock ε₁ ε₂ N x = ∑ m ∈ x.coeff.support.filter (inFilt N),
      x.coeff m • toFock ε₁ ε₂ N (basis m : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) := by
    conv_lhs => rw [eq_sum_basis x, map_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split
    · rw [map_smul]
    · rename_i h; rw [map_smul, toFock_basis_eq_zero ε₁ ε₂ N h, smul_zero]
  constructor
  · intro h m hm
    by_contra hne
    rw [hsplit] at h
    have h1 := linearIndependent_iff'.mp (wN_linearIndependent ε₁ ε₂ N)
      ((x.coeff.support.filter (inFilt N)).subtype (inFilt N)) (fun m => x.coeff m.1) (by
        rw [Finset.sum_subtype_eq_sum_filter (f := fun m => x.coeff m •
          toFock ε₁ ε₂ N (basis m : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂))), Finset.filter_filter]
        simpa only [and_self] using h) ⟨m, hm⟩
      (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, hm⟩))
    exact hne h1
  · intro h
    rw [hsplit]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [h m (Finset.mem_filter.mp hm).2, zero_smul]

/-- The algebra `W_N` (with its `U(1)` current): the image in `N` free bosons. -/
def wN : VertexSubalgebra R (MultiHeisenbergVOA R N (level₃ ε₁ ε₂)) :=
  VertexSubalgebra.map (toFock ε₁ ε₂ N) (VertexSubalgebra.top _)

/-- `W_N` is spanned by the monomials in `u₁, …, u_N` and their derivatives. -/
theorem wN_eq_span : (wN ε₁ ε₂ N).carrier = Submodule.span R (Set.range
    fun m : {m : WMonomial // inFilt N m} =>
      toFock ε₁ ε₂ N (basis m.1 : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, _, rfl⟩
    change toFock ε₁ ε₂ N x ∈ _
    rw [eq_sum_basis x, map_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hm : inFilt N m
    · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
    · rw [toFock_basis_eq_zero ε₁ ε₂ N hm]; exact zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨basis m.1, trivial, rfl⟩

/-! ### The finite quotient in the original boson normalization -/

/-- The change of the parameter `λ` of `𝒲_{1+∞}(α, λ)` along an equality `λ₁ = λ₂` is onto. -/
theorem castParamHom_surjective {α lam₁ lam₂ : R} (h : lam₁ = lam₂) :
    Function.Surjective (UniversalW1InfAt.castParamHom (α := α) h) := by
  subst h
  exact fun y => ⟨y, rfl⟩

/-- The finite rank algebra of Gaiotto–Rapčák–Zhou at `α = ε₃/ε₁`. -/
abbrev finiteMiura := wLSubalgebra (alphaOf ε₁ ε₂) N

/-- The free-boson change of normalization `Jᵢ ↦ ε₂ jᵢ` used by the finite quotient. -/
def finiteRescaling :
    VertexAlgEquiv R (MultiHeisenbergVOA R N (alphaOf ε₁ ε₂ + 1))
      (MultiHeisenbergVOA R N (level₃ ε₁ ε₂)) :=
  bosonRescaleEquiv N ε₂ (alphaOf_add_one ε₁ ε₂)

/-- The map to the finite algebra before changing the normalization of its currents. -/
def toFiniteMiura :
    VertexAlgHom R (W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) (finiteMiura ε₁ ε₂ N).carrier :=
  (truncationWInf (alphaOf ε₁ ε₂) N).comp ((UniversalW1InfAt.castParamHom (lamOf_level₃ ε₁ ε₂ N)).comp
    (toRational ε₁ ε₂ (N * level₃ ε₁ ε₂)).hom)

/-- Every state of the finite algebra lifts to the universal algebra at this level. -/
theorem toFiniteMiura_surjective : Function.Surjective (toFiniteMiura ε₁ ε₂ N) := by
  intro z
  obtain ⟨w, hw⟩ := truncationWInf_surjective (alphaOf ε₁ ε₂) N z
  obtain ⟨w', rfl⟩ := castParamHom_surjective (lamOf_level₃ ε₁ ε₂ N) w
  refine ⟨(toRational ε₁ ε₂ _).symm w', ?_⟩
  change truncationWInf (alphaOf ε₁ ε₂) N (UniversalW1InfAt.castParamHom (lamOf_level₃ ε₁ ε₂ N)
    (toRational ε₁ ε₂ _ ((toRational ε₁ ε₂ _).symm w'))) = z
  rw [VertexAlgEquiv.apply_symm_apply, hw]

/-- The free-field representation factors through the finite quotient and rescaling. -/
theorem toFock_via_finiteMiura (x : W1Inf R ε₁ ε₂ (N * level₃ ε₁ ε₂)) :
    toFock ε₁ ε₂ N x = finiteRescaling ε₁ ε₂ N (toFiniteMiura ε₁ ε₂ N x).val := by
  exact congrArg (fun v => finiteRescaling ε₁ ε₂ N v)
    (truncationWInf_val (alphaOf ε₁ ε₂) N
      (UniversalW1InfAt.castParamHom (lamOf_level₃ ε₁ ε₂ N) (toRational ε₁ ε₂ _ x))).symm

end W1Inf

end W1Infinity
