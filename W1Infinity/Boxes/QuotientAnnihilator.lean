module

public import W1Infinity.Boxes.BoxSubmodules
public import W1Infinity.Boxes.Ideals
public import W1Infinity.VertexAlgebra.Annihilator

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.ExactAnnihilator
import W1Infinity.Boxes.FaithfulTensor
import W1Infinity.Boxes.FockModules
import W1Infinity.Boxes.LegTypeTensor
import W1Infinity.Yangian.RationalModules

/-!
# The annihilators of the quotients of the modules of plane partitions

Let `K` be a field that contains `ℚ`, let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `Λ` be a triple of
Young diagrams. Let `X` be the module of `W_{1+∞}` of level `ψ` with the basis `x_T`, where `T` runs through all plane
partitions with the asymptotic Young diagrams `Λ` (`legsModule`, `legsBasis`). For a box `N` outside of the legs with
`σ₃ψ + h_N = 0` let `X_N` be the submodule that is spanned by the `x_T` for which `T` contains `N` (`legsSpan`), and
let `I_N` be the ideal of the box `N` of the algebra (`boxIdeal`).

* `act_mem_legsSpan`, `boxIdeal_le_annihilator_of_ker_eq`: the ideal `I_N` acts by zero on the quotient `X/X_N`. For
  `N = (N₁, N₂, N₃)` this means that `X/X_N` is a module of the corner algebra `Y_{N₁N₂N₃}`.
* `ker_le_legsSpan`: let `f : X → U` be a homomorphism, and let `v` be the image of the highest weight vector. If all
  elements of the algebra that annihilate `v` belong to `I_N`, then the kernel of `f` is contained in `X_N`.

*Proof.* Let `N'` be the first box on the line of `N` in the direction `(1,1,1)` that lies outside of the legs. Then
`N = N' + (k,k,k)` with `k ≥ 0`. The proof is by induction on `k`. The irreducible module `M` with the function of the
legs has the annihilator `I_{N'}` (`annihilator_legs`). Let `P` be the quotient of the vacuum module of level zero by
the ideal of the box `(k,k,k)`, and let `w` be the image of the vacuum. The ideal `I_N` annihilates `M ⊗ P`, because
`N = N' + (k,k,k)`. The vector `v ⊗ w`, where `v` is the highest weight vector of `M`, has the leg type `Λ`
(`HasLegType.tmul`). So there is a homomorphism `f : X → M ⊗ P` that maps the highest weight vector to `v ⊗ w`, and
`I_N` maps `X` to the kernel of `f`. It remains to show that the kernel of `f` is contained in `X_N`. By the
classification of the submodules it is zero or equal to `X_c` for a box `c = N' + (j,j,j)`. If `j < k`, then by
induction the ideal `I_c` annihilates `X/X_c`, and hence `v ⊗ w`. But the elements that annihilate `v ⊗ w` belong to
`I_N` (`mem_boxIdeal_of_act_tmul_eq_zero`). So `I_c` is contained in `I_N`, and `N ≤ c`, a contradiction. So `j ≥ k`,
and `X_c` is contained in `X_N`. The last statement follows in the same way from the first one and the classification
of the submodules.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Inf VertexSuperAlgebra
open VertexModule (IsSubmodule IsHom annihilator)
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} {hε : LinearIndependent ℚ ![ε₁, ε₂]} {ψ : K}
  {Λ : Fin 3 → YoungDiagram} {N : Box}

section Construction

attribute [local instance] tensorModule

/-- The theorem `act_mem_legsSpan`, by induction on the number `k` with `N = N' + k(1,1,1)`, where `N'` is the first
box on the line of `N` outside of the legs. -/
private theorem act_mem_legsSpan_aux (k : ℕ) : ∀ (ψ : K) (N : Box), N ∉ (legs Λ).boxes →
    (∀ i, N i = (legs Λ).firstOutside N i + k) → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0 →
      ∀ a ∈ boxIdeal hε ψ N, ∀ (n : ℤ) (x : (legsModule hε ψ Λ).carrier),
        VertexModule.act (R := K) n a x ∈ legsSpan hε ψ Λ N := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ψ' N hN hk hψ
    obtain ⟨ψ, rfl⟩ : ∃ ψ, ψ' = ψ + 0 := ⟨ψ', (add_zero ψ').symm⟩
    -- the box `N` is the sum of the first box `N'` and the box `d = (k,k,k)`
    set N' := (legs Λ).firstOutside N with hN'
    let d : Box := fun _ => k
    have hNd : N' + d = N := funext fun i => (hk i).symm
    have hd : sigma₃ ε₁ ε₂ * 0 + boxWeight ε₁ ε₂ d = 0 := by simp only [d, boxWeight, eps₃]; ring
    have hψ' : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N' = 0 := by
      rw [← hNd, boxWeight_add] at hψ
      linear_combination hψ - hd
    -- the irreducible module `M` for the legs `Λ`, and the quotient `P` of the vacuum module of level zero
    obtain ⟨M, _, _, _, ω, v, hM, hv0, hv, hω⟩ := exists_irreducible_legs hε ψ Λ
    let instW := VertexModule.adjoint K (W1Inf K ε₁ ε₂ 0)
    have hI : IsSubmodule K (W1Inf K ε₁ ε₂ 0) (boxIdeal hε 0 d) := fun n a x hx => isIdeal_boxIdeal hε hd a n x hx
    let instP : VertexModule K (W1Inf K ε₁ ε₂ 0) (W1Inf K ε₁ ε₂ 0 ⧸ boxIdeal hε 0 d) := VertexModule.quotient hI
    have hg : IsHom K (W1Inf K ε₁ ε₂ 0) (boxIdeal hε 0 d).mkQ := VertexModule.isHom_mkQ hI
    set w := (boxIdeal hε 0 d).mkQ (vac (𝕜 := K)) with hw
    have hw0 : w ≠ 0 := fun h => vac_notMem_boxIdeal hε d ((Submodule.Quotient.mk_eq_zero _).mp h)
    have hwP : IsHighestWeight ε₁ ε₂ 0 _ 0 w := (isHighestWeight_vac ε₁ ε₂ 0).map hg
    -- the elements that annihilate `v` and `w`
    have hannM := annihilator_legs hε (N := N) (by rwa [add_zero] at hψ) hM hv hv0 hω
    have hannv : ∀ a : W1Inf K ε₁ ε₂ ψ, (∀ n : ℤ, VertexModule.act (R := K) n a v = 0) → a ∈ boxIdeal hε ψ N' :=
      IsBoxFaithful.of_isIrreducible hM hannM.le v hv0
    have hannw : ∀ a : W1Inf K ε₁ ε₂ 0, (∀ n : ℤ, VertexModule.act (R := K) n a w = 0) → a ∈ boxIdeal hε 0 d :=
      fun a ha => by
        have h1 := ha (-1)
        rw [hw, ← hg, VertexModule.adjoint_act, prod_neg_one_vac] at h1
        exact (Submodule.Quotient.mk_eq_zero _).mp h1
    have hannP : boxIdeal hε 0 d ≤ annihilator K (W1Inf K ε₁ ε₂ 0) (W1Inf K ε₁ ε₂ 0 ⧸ boxIdeal hε 0 d) :=
      fun a ha => VertexModule.mem_annihilator.mpr fun n => LinearMap.ext fun y => by
        obtain ⟨y, rfl⟩ := (boxIdeal hε 0 d).mkQ_surjective y
        rw [← hg, LinearMap.zero_apply]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ((isIdeal_boxIdeal hε hd).prod_right ha y n)
    -- the vector `v ⊗ w` has the leg type, so there is a homomorphism `f` with `f(v₀) = v ⊗ w`
    obtain ⟨f, hf, hfv⟩ := (HasLegType.of_isIrreducible (hε := hε) hM hv hv0 hω).tmul hg
    have hvw : v ⊗ₜ[K] w ≠ 0 := RationalModules.tmul_ne_zero hv0 hw0
    -- the ideal of the box `N` annihilates `M ⊗ P`, so it maps everything to the kernel of `f`
    have h1 : ∀ a ∈ boxIdeal hε (ψ + 0) N, ∀ (n : ℤ) (x : (legsModule hε (ψ + 0) Λ).carrier),
        VertexModule.act (R := K) n a x ∈ LinearMap.ker f := fun a ha n x => by
      have h2 := PointedModule.boxIdeal_le_annihilator_tensor hε (P := ⟨M, v, ω, hv0, hv⟩) (Q := ⟨_, w, 0, hw0, hwP⟩)
        hψ' hd hannM.ge hannP (hNd ▸ ha)
      rw [LinearMap.mem_ker, hf]
      exact LinearMap.congr_fun (VertexModule.mem_annihilator.mp h2 n) (f x)
    suffices h3 : LinearMap.ker f ≤ legsSpan hε (ψ + 0) Λ N from fun a ha n x => h3 (h1 a ha n x)
    rcases (isSubmodule_legsModule_iff hε).mp hf.ker with h | h | ⟨c, hc, hcψ, h⟩
    · rw [h]; exact bot_le
    · exact (hvw (hfv ▸ LinearMap.mem_ker.mp (h ▸ Submodule.mem_top))).elim
    · rw [h, legsSpan_le_iff hε hc hN]
      -- the box `c` lies on the line of `N`, so `c = N' + j(1,1,1)`
      obtain ⟨m, hm⟩ := (boxWeight_eq_iff hε (b := c) (b' := N)).mp (by linear_combination hcψ - hψ)
      obtain ⟨j, hj⟩ := BoxSet.exists_eq_firstOutside_add hc
      have hcN : ∀ i, (legs Λ).firstOutside c i = N' i := fun i => by
        have h2 := (legs Λ).coe_firstOutside c i
        have h3 : (N' i : ℤ) = N i + (legs Λ).depth N := (legs Λ).coe_firstOutside N i
        rw [(legs Λ).depth_eq_sub hm] at h2
        have h4 := hm i
        omega
      by_cases hjk : j < k
      · -- for `j < k` the ideal of the box `c` annihilates `v ⊗ w`, so it is contained in the ideal of the box `N`
        refine (boxIdeal_le_iff hε (ψ := ψ + 0)).mp fun a ha => ?_
        rw [← hNd]
        refine mem_boxIdeal_of_act_tmul_eq_zero hψ' hd hannv hannw fun n => ?_
        rw [← hfv, ← hf]
        exact LinearMap.mem_ker.mp (h ▸ ih j hjk (ψ + 0) c hc hj hcψ a ha n _)
      · refine Pi.le_def.mpr fun i => ?_
        have h2 := hj i
        have h3 := hk i
        have h4 := hcN i
        omega

end Construction

/-- **The ideal of the box `N` annihilates the quotient by the plane partitions that contain `N`.** Let `N` be a box
outside of the legs `Λ`, and let `σ₃ψ + h_N = 0`. If `a` belongs to the ideal of the box `N`, then all operators
`a₍ₙ₎` map the module of all plane partitions with the legs `Λ` to the submodule that is spanned by the `x_T` for
which `T` contains `N`. -/
theorem act_mem_legsSpan (hN : N ∉ (legs Λ).boxes) (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) {a : W1Inf K ε₁ ε₂ ψ}
    (ha : a ∈ boxIdeal hε ψ N) (n : ℤ) (x : (legsModule hε ψ Λ).carrier) :
    VertexModule.act (R := K) n a x ∈ legsSpan hε ψ Λ N := by
  obtain ⟨k, hk⟩ := BoxSet.exists_eq_firstOutside_add hN
  exact act_mem_legsSpan_aux k ψ N hN hk hψ a ha n x

variable {U : Type*} [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U]
  {f : (legsModule hε ψ Λ).carrier →ₗ[K] U}

/-- **The quotients are modules of the corner algebras.** Let `N` be a box outside of the legs `Λ`, and let
`σ₃ψ + h_N = 0`. Let `f` be a homomorphism from the module of all plane partitions with the legs `Λ` onto a module
`U`, whose kernel is spanned by the `x_T` for which `T` contains `N`. Then the ideal of the box `N` acts by zero on
`U`. -/
theorem boxIdeal_le_annihilator_of_ker_eq (hN : N ∉ (legs Λ).boxes)
    (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) (hf : IsHom K (W1Inf K ε₁ ε₂ ψ) f) (hs : Function.Surjective f)
    (hk : LinearMap.ker f = legsSpan hε ψ Λ N) : boxIdeal hε ψ N ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) U := fun a ha =>
  VertexModule.mem_annihilator.mpr fun n => LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := hs y
    rw [← hf, LinearMap.zero_apply, ← LinearMap.mem_ker, hk]
    exact act_mem_legsSpan hN hψ ha n x

/-- **The kernel from the annihilator.** Let `N` be a box outside of the legs `Λ`. Let `f` be a homomorphism from the
module of all plane partitions with the legs `Λ` to a module `U`, and let `v` be the image of the highest weight
vector. Suppose that every element `a` with `a₍ₙ₎v = 0` for all `n` belongs to the ideal of the box `N`. Then the
kernel of `f` is contained in the span of the `x_T` for which `T` contains `N`. -/
theorem ker_le_legsSpan (hN : N ∉ (legs Λ).boxes)
    (hf : IsHom K (W1Inf K ε₁ ε₂ ψ) f) (hann : ∀ a : W1Inf K ε₁ ε₂ ψ,
      (∀ n : ℤ, VertexModule.act (R := K) n a (f (legsModule hε ψ Λ).vector) = 0) → a ∈ boxIdeal hε ψ N) :
    LinearMap.ker f ≤ legsSpan hε ψ Λ N := by
  rcases (isSubmodule_legsModule_iff hε).mp hf.ker with h | h | ⟨c, hc, hcψ, h⟩
  · rw [h]; exact bot_le
  · -- if `v = 0`, then the vacuum belongs to the ideal
    refine (vac_notMem_boxIdeal hε N (hann _ fun n => ?_)).elim
    rw [LinearMap.mem_ker.mp (h ▸ Submodule.mem_top : (legsModule hε ψ Λ).vector ∈ LinearMap.ker f), map_zero]
  · -- the ideal of the box `c` annihilates `v`, so it is contained in the ideal of the box `N`
    rw [h, legsSpan_le_iff hε hc hN]
    refine (boxIdeal_le_iff hε (ψ := ψ)).mp fun a ha => hann a fun n => ?_
    rw [← hf]
    exact LinearMap.mem_ker.mp (h ▸ act_mem_legsSpan hc hcψ ha n _)

end W1Infinity
