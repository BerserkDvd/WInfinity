module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import W1Infinity.Boxes.FockModules
public import W1Infinity.Yangian.Divisors

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.BosonStep
import W1Infinity.Boxes.CornerWeights
import W1Infinity.Boxes.CyclicTensor
import W1Infinity.Boxes.RationalWeights
import W1Infinity.Boxes.TensorCharacter
import W1Infinity.Yangian.LevelTwo

/-!
# Generic modules of the corner algebras

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. Two elements of `K` are
equivalent if their difference belongs to the lattice `ℤε₁ + ℤε₂`. The module of one boson of the kind `i` with the
position `x` is the irreducible module with the function `(u - x - εᵢ)/(u - x)` (`exists_boson`). If `P` has the level
`ψ` and the function `ψ_P(u)`, then the function of a tensor product `P ⊗ F` is `ψ_P(u) ψ_F(u + σ₃ψ)`
(`PointedModule.psi_tensor`). So if `F` is the module of one boson with the position `x + σ₃ψ`, then this boson has the
position `x` in the tensor product.

* `isIrreducible_tensor_boson`: let `P` be an irreducible module with a highest weight vector and with a function of
  the form `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`, with zeros `z` and poles `q` in `K`, and let `F` be the module of
  one boson. If no zero and no pole is equivalent to the position of the boson in the tensor product `P ⊗ F`, then
  `P ⊗ F` is irreducible.

Consider bosons of the kinds `i₁, …, i_N` at the positions `x₁, …, x_N`, no two of which are equivalent. Let `M` be an
irreducible module with a highest weight vector `v` and with the function `∏ₐ (u - xₐ - ε_{iₐ})/(u - xₐ)`. All modules
of this kind are isomorphic (`IsHighestWeight.exists_linearEquiv_iff_highestPsi`).

* `exists_irreducible_generic`: there is such a module. In the proof it is constructed as a tensor product of modules of
  single bosons. The positions of these modules are chosen such that the bosons have the positions `x₁, …, x_N` in the
  tensor product.
* `finrank_eigenspace_generic`, `character_generic`: `M` has the character of `N` free bosons, as Procházka and Rapčák
  state in arXiv:1808.08837, (4.20). Let `L₀v = hv`. The generating function of the dimensions of the eigenspaces of
  `L₀` for `h`, `h + 1`, … is `(∑ₘ p(m) qᵐ)^N = ∏_{k ≥ 1} (1 - q^k)^{-N}` with the number `p(m)` of partitions of `m`.
* `annihilator_generic`: let `Nᵢ` be the number of the bosons of the kind `i`. The annihilator of `M` is the kernel of
  the homomorphism from `W_{1+∞}` to the corner algebra `Y_{N₁N₂N₃}`. So `M` is a faithful module of `Y_{N₁N₂N₃}`.

For arbitrary positions of the bosons `Y_{N₁N₂N₃}` has an irreducible module with a highest weight vector and with this
function (`exists_corner_module_of_bosons`). Through the homomorphism from `W_{1+∞}` to `Y_{N₁N₂N₃}` it is a module of
`W_{1+∞}`. So for generic positions the last two statements describe this module of `Y_{N₁N₂N₃}`.

*Proof of the first statement.* Let `v` and `w` be the highest weight vectors of `P` and `F`, and let `ψ_P(u)` be the
function of `P`. The function of `P ⊗ F` is `ψ_P(u)(u - x - εᵢ)/(u - x)`, where `x` is the position of the boson in
the tensor product. The zero `x + εᵢ` of the second factor is equivalent to `x`. So `ψ_P(u)` has no pole that is
equivalent to this zero, and therefore every submodule of `P ⊗ F` different from zero contains `v ⊗ w`
(`tmul_mem_of_isSubmodule`). The weight `h_c` of a box `c` belongs to `ℤε₁ + ℤε₂`. So `ψ_P(u)` has no zero at the
points `x + h_c`, and therefore `v ⊗ w` generates `P ⊗ F` (`generated_tensor_boson_eq_top`). It follows that every
submodule different from zero is equal to `P ⊗ F`.

*Proof of the second statement.* We use induction on `N`. For `N = 0` the function is `1`. There is an irreducible
module with a highest weight vector and with this function (`exists_pointedModule`), and it is one-dimensional. Let
`N ≥ 1`. Let `P` be the module for the first `N - 1` bosons, let `ψ` be its level, and let `F` be the module of one
boson of the kind `i_N` with the position `x_N + σ₃ψ`. Then `P ⊗ F` has the function of the `N` bosons. The function
of `P` has the zeros `xₐ + ε_{iₐ}` and the poles `xₐ` with `a < N`. They are equivalent to the positions `xₐ`, and
therefore not equivalent to `x_N`. So `P ⊗ F` is irreducible by the first statement.

*Proof of the third statement.* It is enough to consider the module that has been constructed. For `N = 0` all `e_j`
annihilate the highest weight vector `v`, because the module is irreducible and has the function `1`
(`IsHighestWeight.polyOp_eq_zero`). So the module consists of the multiples of `v`. In the step from `N - 1` to `N` the
generating function for `P ⊗ F` is the product of the generating functions for `P` and for `F`
(`finrank_eigenspace_tmul`), and the one for `F` is `∑ₘ p(m) qᵐ` (`finrank_eigenspace_boson`). The product formula is
Euler's formula for the number of partitions (`euler_partition_pow`).

*Proof of the fourth statement.* The kernel of `W_{1+∞} → Y_{N₁N₂N₃}` is the ideal of the box `(N₁, N₂, N₃)`
(`ker_corner`). By induction on `N` this ideal contains the annihilator of the module that has been constructed. For
`N = 0` this holds because the ideal of the box `0` is the largest proper ideal
(`annihilator_le_boxIdeal_of_eq_zero`). Let `N ≥ 1`, and let `b` be the box that belongs to the first `N - 1` bosons
in the same way. By induction the annihilator of `P` is contained in the ideal of `b`. The function of `P` has no zero
at the points `x_N + h_c`, where `c` is a box. So the annihilator of `P ⊗ F` is contained in the ideal of the box
`b + eᵢ` with `i = i_N`, where `e₁, e₂, e₃` are the unit vectors (`annihilator_le_boxIdeal_add_single`). Conversely,
the ideal of the box `(N₁, N₂, N₃)` annihilates `M`, for arbitrary positions of the bosons. For `M` is a quotient of a
submodule of a Fock module (`IsHighestWeight.annihilator_le`), and the Fock module is a module of `Y_{N₁N₂N₃}`
(`exists_fock`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA VertexSuperAlgebra Polynomial RationalModules
open VertexModule (IsIrreducible annihilator)
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K}

/-- **Adding a boson in generic position.** Let `P` be an irreducible module with a highest weight vector and with the
function `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`. Let `F` be an irreducible module with the function of one boson of the
kind `i`, which has the position `x` in the tensor product. If no element of `Z` and of `Q` belongs to `x + ℤε₁ + ℤε₂`,
then `P ⊗ F` is irreducible. -/
theorem isIrreducible_tensor_boson (hε : LinearIndependent ℚ ![ε₁, ε₂]) {P : PointedModule ε₁ ε₂ ψ}
    (hP : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) P.carrier) {Z Q : Multiset K}
    (hd : HasDivisor (sigma₃ ε₁ ε₂) P.psi Z Q) {i : Fin 3} {F : PointedModule ε₁ ε₂ χ}
    (hF : IsIrreducible K (W1Inf K ε₁ ε₂ χ) F.carrier) {x : K} (hdF : HasDivisor (sigma₃ ε₁ ε₂) F.psi
      {x + boxWeight ε₁ ε₂ (Pi.single i 1) + sigma₃ ε₁ ε₂ * ψ} {x + sigma₃ ε₁ ε₂ * ψ})
    (hx : ∀ y ∈ Z + Q, ∀ m n : ℤ, y ≠ x + (m * ε₁ + n * ε₂)) :
    IsIrreducible K (W1Inf K ε₁ ε₂ (ψ + χ)) (P.tensor F).carrier := by
  classical
  have hσ := sigma₃_ne_zero_of_independent hε
  have hlF : HasZerosPoles (sigma₃ ε₁ ε₂) F.psi
      [(x + boxWeight ε₁ ε₂ (Pi.single i 1) + sigma₃ ε₁ ε₂ * ψ, x + sigma₃ ε₁ ε₂ * ψ)] := hasDivisor_coe_iff.mp hdF
  -- the points `x + h_c + mε₁ + nε₂` belong to neither `Z` nor `Q`
  have h1 : ∀ y ∈ Z + Q, ∀ (c : Box) (m n : ℤ), y ≠ x + boxWeight ε₁ ε₂ c + (m * ε₁ + n * ε₂) := fun y hy c m n h =>
    hx y hy (c 0 - c 2 + m) (c 1 - c 2 + n) (by rw [h, boxWeight, eps₃]; push_cast; ring)
  -- the function of `P` has no zero at the points `x + h_c`, so `v ⊗ w` generates `P ⊗ F`
  have h2 : VertexModule.generated K (W1Inf K ε₁ ε₂ (ψ + χ)) (P.tensor F).vector = ⊤ := by
    obtain ⟨l, hl, rfl, rfl⟩ := hd.exists_list
    refine generated_tensor_boson_eq_top hε hP hl (fun c _ => ?_) hF (by rwa [add_right_comm] at hlF)
    rw [List.count_eq_zero.mpr fun h => h1 _ (Multiset.mem_add.mpr (Or.inl h)) c 0 0 (by simp)]
    exact Nat.zero_le _
  -- it is enough to show that a submodule `S ≠ 0` contains `v ⊗ w`
  refine ⟨⟨_, 0, (P.tensor F).vector_ne_zero⟩, fun S hS => or_iff_not_imp_left.mpr fun hS0 =>
    top_le_iff.mp (h2.ge.trans (VertexModule.generated_le hS (tmul_mem_of_isSubmodule hσ P.isHighestWeight
      P.vector_ne_zero hP F.isHighestWeight F.vector_ne_zero hF hlF (fun m n q hq => ?_) hS hS0)))⟩
  -- the function of `P` has no pole at `x + εᵢ + mε₁ + nε₂`
  have h3 := (hd.mem_hankelIdeal_iff_dvd hσ).mp hq
  rw [mul_assoc] at h3
  refine (hd.mem_hankelIdeal_iff_dvd hσ).mpr (IsCoprime.dvd_of_dvd_mul_left
    ((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun h => ?_).symm h3)
  rw [dvd_iff_isRoot, ← mem_roots (monic_multisetProd_X_sub_C Q).ne_zero, roots_multiset_prod_X_sub_C] at h
  exact h1 _ (Multiset.mem_add.mpr (Or.inr h)) (Pi.single i 1) m n (by ring)

/-- **One-dimensional modules.** Let `M` be generated by a highest weight vector `v ≠ 0` with `L₀v = hv`, and suppose
that all `e_j` annihilate `v`. Then `M` consists of the multiples of `v`. So the eigenspace of `L₀` for `h + n` has
the dimension one for `n = 0`, and it is zero for `n ≥ 1`. -/
theorem finrank_eigenspace_of_yangianE_eq_zero {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {ω : ℕ → K} {v : M} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)
    (hM : VertexModule.generated K (W1Inf K ε₁ ε₂ ψ) v = ⊤) (h0 : ∀ j, yangianE ε₁ ε₂ ψ M j v = 0) {h : K}
    (hh : modeL ε₁ ε₂ ψ M 0 v = h • v) (n : ℕ) : FiniteDimensional K ((modeL ε₁ ε₂ ψ M 0).eigenspace (h + n)) ∧
      Module.finrank K ((modeL ε₁ ε₂ ψ M 0).eigenspace (h + n)) = if n = 0 then 1 else 0 := by
  -- the eigenspace for `h + n` is spanned by the vectors `e_{j₁} ⋯ e_{jₙ} v`
  rw [← hv.raised_eq_eigenspace hh hM]
  cases n with
  | zero => exact ⟨inferInstance, finrank_span_singleton hv0⟩
  | succ n =>
    have h1 : Yangian.raised (yangianE ε₁ ε₂ ψ M) v (n + 1) = ⊥ := by
      induction n with
      | zero => simp [Yangian.raisedFrom, Submodule.map_span, h0]
      | succ n ih => exact iSup_eq_bot.mpr fun j => (congrArg _ ih).trans (Submodule.map_bot _)
    rw [h1]
    exact ⟨inferInstance, finrank_bot K _⟩

/-- **Bosons in generic position.** Let `l` be a list of pairs `(i, x)`: for every pair there is a boson of the kind `i`
with the position `x`. Suppose that no two positions differ by an element of `ℤε₁ + ℤε₂`. Let `N` be the number of the
bosons, and let `Nᵢ` be the number of the bosons of the kind `i`. At the level with `σ₃ψ = -(N₁ε₁ + N₂ε₂ + N₃ε₃)` there
is an irreducible module with a highest weight vector and with the function `∏ (u - x - εᵢ)/(u - x)`. Its annihilator is
contained in the ideal of the box `(N₁, N₂, N₃)`. If `L₀` has the eigenvalue `h` on the highest weight vector, then the
eigenspace of `L₀` for `h + n` is finite dimensional, and its dimension is the coefficient of `qⁿ` in `(∑ₘ p(m) qᵐ)^N`,
where `p(m)` is the number of partitions of `m`. The module is constructed as the tensor product of the modules of the
single bosons. -/
theorem exists_irreducible_generic (hε : LinearIndependent ℚ ![ε₁, ε₂]) {l : List (Fin 3 × K)}
    (hl : l.Pairwise fun s t => ∀ m n : ℤ, t.2 ≠ s.2 + (m * ε₁ + n * ε₂))
    (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ (kinds l) = 0) : ∃ P : PointedModule ε₁ ε₂ ψ,
      IsIrreducible K (W1Inf K ε₁ ε₂ ψ) P.carrier ∧
        HasZerosPoles (sigma₃ ε₁ ε₂) P.psi (l.map fun s => (s.2 + ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1, s.2)) ∧
        annihilator K (W1Inf K ε₁ ε₂ ψ) P.carrier ≤ boxIdeal hε ψ (kinds l) ∧
        ∀ h : K, modeL ε₁ ε₂ ψ P.carrier 0 P.vector = h • P.vector → ∀ n : ℕ,
          FiniteDimensional K ((modeL ε₁ ε₂ ψ P.carrier 0).eigenspace (h + n)) ∧
            Module.finrank K ((modeL ε₁ ε₂ ψ P.carrier 0).eigenspace (h + n)) =
              PowerSeries.coeff n ((PowerSeries.mk fun m => Fintype.card (Nat.Partition m)) ^ l.length) := by
  classical
  have hσ := sigma₃_ne_zero_of_independent hε
  simp only [← boxWeight_single]
  -- the zero and the pole of the function of one boson
  set f : Fin 3 × K → K × K := fun s => (s.2 + boxWeight ε₁ ε₂ (Pi.single s.1 1), s.2)
  induction l using List.reverseRecOn generalizing ψ with
  | nil =>
    -- in the irreducible module with the function `1` all `e_j` annihilate the highest weight vector
    obtain ⟨P, hP, hd⟩ := exists_pointedModule (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) hσ (Z := 0) (Q := 0) rfl
      (by simpa [kinds_eq_sum, boxWeight] using hψ)
    have := hP.nontrivial
    refine ⟨P, hP, hasDivisor_coe_iff.mp hd, annihilator_le_boxIdeal_of_eq_zero hε hψ ⟨0, rfl⟩, fun h hh n => ?_⟩
    rw [List.length_nil, pow_zero, PowerSeries.coeff_one]
    refine finrank_eigenspace_of_yangianE_eq_zero P.isHighestWeight P.vector_ne_zero
      (hP.generated_eq_top P.vector_ne_zero) (fun j => ?_) hh n
    rw [← Yangian.polyOp_X_pow (yangianE ε₁ ε₂ ψ P.carrier)]
    exact P.isHighestWeight.polyOp_eq_zero P.vector_ne_zero hP ((hd.mem_hankelIdeal_iff_dvd hσ).mpr (by simp))
  | append_singleton l s ih =>
    obtain ⟨i, x⟩ := s
    -- `χ` is the level of the last boson, and `ψ` is the level of the other bosons
    obtain ⟨χ, hχ⟩ : ∃ χ, sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ (Pi.single i 1) = 0 :=
      ⟨-(boxWeight ε₁ ε₂ (Pi.single i 1) / sigma₃ ε₁ ε₂), by rw [mul_neg, mul_div_cancel₀ _ hσ, neg_add_cancel]⟩
    obtain ⟨ψ, rfl⟩ : ∃ ψ', ψ = ψ' + χ := ⟨ψ - χ, (sub_add_cancel ψ χ).symm⟩
    rw [show kinds (l ++ [(i, x)]) = kinds l + Pi.single i 1 by simp [kinds_eq_sum]] at hψ ⊢
    have hψ' : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ (kinds l) = 0 := by
      rw [boxWeight_add] at hψ
      linear_combination hψ - hχ
    obtain ⟨hl, -, hs⟩ := List.pairwise_append.mp hl
    obtain ⟨P, hP, h1, h2, h3⟩ := ih hl hψ'
    -- the module `F` of the last boson, moved to the position that is needed in the tensor product `P ⊗ F`
    obtain ⟨F, hF, h4, -, -⟩ := exists_boson hε hχ (x + sigma₃ ε₁ ε₂ * ψ)
    -- the zeros and the poles of the function of `P` are not equivalent to `x`
    have h5 : ∀ y ∈ ((l.map f).map Prod.fst : Multiset K) + ((l.map f).map Prod.snd : Multiset K), ∀ m n : ℤ,
        y ≠ x + (m * ε₁ + n * ε₂) := fun y hy m n h => by
      obtain ⟨t, ht, c, rfl⟩ : ∃ t ∈ l, ∃ c : Box, t.2 + boxWeight ε₁ ε₂ c = y := by
        simp only [List.map_map, Multiset.mem_add, Multiset.mem_coe, List.mem_map] at hy
        exact hy.elim (fun ⟨t, ht, h⟩ => ⟨t, ht, _, h⟩) fun ⟨t, ht, h⟩ => ⟨t, ht, 0, by rwa [boxWeight_zero, add_zero]⟩
      rw [boxWeight, eps₃] at h
      exact hs t ht (i, x) (List.mem_singleton_self _) (c 0 - c 2 - m) (c 1 - c 2 - n)
        (by push_cast; linear_combination -h)
    have h6 := isIrreducible_tensor_boson hε hP h1.hasDivisor hF (by rw [add_right_comm]; exact h4.hasDivisor) h5
    have h7 : HasZerosPoles (sigma₃ ε₁ ε₂) (P.tensor F).psi ((l ++ [(i, x)]).map f) := by
      rw [PointedModule.psi_tensor, List.map_append]
      convert h1.mulSeq (h4.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ))) using 3
      rw [List.map_singleton, List.map_singleton, List.singleton_inj, Prod.ext_iff]
      constructor <;> ring
    refine ⟨P.tensor F, h6, h7, ?_, fun c hc n => ?_⟩
    · -- the function of `P` has no zero at the points `x + h_c`
      refine annihilator_le_boxIdeal_add_single hε hψ' hP h1 h2 (x := x) (fun c _ => ?_) h6 (by simpa using h7)
      rw [List.count_eq_zero.mpr fun h => h5 _ (Multiset.mem_add.mpr (Or.inl h)) (c 0 - c 2) (c 1 - c 2)
        (by rw [boxWeight, eps₃]; push_cast; ring)]
      exact Nat.zero_le _
    · -- the character of `P ⊗ F` is the product of the characters of `P` and `F`
      obtain ⟨h, hh⟩ := P.isHighestWeight.exists_modeL_zero
      obtain ⟨h', hh'⟩ := F.isHighestWeight.exists_modeL_zero
      have h8 := finrank_eigenspace_boson hε hF F.isHighestWeight F.vector_ne_zero h4.hasDivisor hh'
      obtain ⟨h9, h10⟩ := finrank_eigenspace_tmul P.isHighestWeight P.vector_ne_zero F.isHighestWeight F.vector_ne_zero
        (hP.generated_eq_top P.vector_ne_zero) (hF.generated_eq_top F.vector_ne_zero) hh hh' hc
        (fun a => (h3 h hh a).1) (fun b => (h8 b).1) n
      refine ⟨h9, h10.trans ?_⟩
      rw [List.length_append, List.length_singleton, pow_succ, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun s _ => by rw [(h3 h hh _).2, (h8 _).2, PowerSeries.coeff_mk]

/-- **Generic modules of the corner algebras.** Let `l` be a list of pairs `(i, x)`: for every pair there is a boson
of the kind `i` with the position `x`. Suppose that no two positions differ by an element of `ℤε₁ + ℤε₂`. Let `M` be
an irreducible module with a highest weight vector `v ≠ 0`, `L₀v = hv`, and with the function
`∏ (u - x - εᵢ)/(u - x)`. Then `M` has the character of free bosons: the eigenspace of `L₀` for `h + n` is finite
dimensional, and its dimension is the coefficient of `qⁿ` in `(∑ₘ p(m) qᵐ)^N`, where `N` is the number of the bosons
and `p(m)` the number of partitions of `m`. This power series is `∏_{k ≥ 1} (1 - q^k)^{-N}` (`character_generic`). -/
theorem finrank_eigenspace_generic (hε : LinearIndependent ℚ ![ε₁, ε₂]) {l : List (Fin 3 × K)}
    (hl : l.Pairwise fun s t => ∀ m n : ℤ, t.2 ≠ s.2 + (m * ε₁ + n * ε₂)) {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M}
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) (hω : HasZerosPoles (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω)
      (l.map fun s => (s.2 + ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1, s.2))) {h : K} (hh : modeL ε₁ ε₂ ψ M 0 v = h • v) (n : ℕ) :
    FiniteDimensional K ((modeL ε₁ ε₂ ψ M 0).eigenspace (h + n)) ∧
      Module.finrank K ((modeL ε₁ ε₂ ψ M 0).eigenspace (h + n)) =
        PowerSeries.coeff n ((PowerSeries.mk fun m => Fintype.card (Nat.Partition m)) ^ l.length) := by
  obtain ⟨P, hP, h1, -, h2⟩ := exists_irreducible_generic hε hl (ψ := ψ)
    (by simpa only [highestPsi_zero] using level_of_mem_bosonNumbers ⟨l, rfl, hω⟩)
  obtain rfl : P.weights = ω := highestPsi_injective ε₁ ε₂ ψ (h1.unique (sigma₃_ne_zero_of_independent hε) hω)
  -- there is an isomorphism `f` from `M` to `P` that maps `v` to the highest weight vector of `P`
  obtain ⟨⟨f, ⟨hf, hfv⟩, -⟩, hb⟩ := hv.existsUnique_isHom hv0 hM P.isHighestWeight P.vector_ne_zero hP
  replace hb := hb f hf hfv
  have h3 : ∀ y, f (modeL ε₁ ε₂ ψ M 0 y) = modeL ε₁ ε₂ ψ P.carrier 0 (f y) := hf _ _
  have h4 : (modeL ε₁ ε₂ ψ M 0).eigenspace (h + n) =
      ((modeL ε₁ ε₂ ψ P.carrier 0).eigenspace (h + n)).comap (LinearEquiv.ofBijective f hb : M →ₗ[K] P.carrier) := by
    ext y
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply, Module.End.mem_eigenspace_iff,
      Module.End.mem_eigenspace_iff, ← h3, ← map_smul, hb.1.eq_iff]
  obtain ⟨h5, h6⟩ := h2 h (by rw [← hfv, ← h3, hh, map_smul]) n
  rw [h4, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  exact ⟨inferInstance, h6⟩

/-- **The character of a generic module as a product.** Under the assumptions of `finrank_eigenspace_generic` the
generating function of the dimensions of the eigenspaces of `L₀` for `h`, `h + 1`, `h + 2`, … is
`∏_{k ≥ 1} (1 - q^k)^{-N}`, where `N` is the number of the bosons. The identity is stated modulo `q^(m+1)`, with the
product over `k ≤ m`. -/
theorem character_generic (hε : LinearIndependent ℚ ![ε₁, ε₂]) {l : List (Fin 3 × K)}
    (hl : l.Pairwise fun s t => ∀ m n : ℤ, t.2 ≠ s.2 + (m * ε₁ + n * ε₂)) {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M}
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) (hω : HasZerosPoles (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω)
      (l.map fun s => (s.2 + ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1, s.2))) {h : K} (hh : modeL ε₁ ε₂ ψ M 0 v = h • v) {m d : ℕ}
    (hd : d ≤ m) : PowerSeries.coeff d
      ((PowerSeries.mk fun n => (Module.finrank K ((modeL ε₁ ε₂ ψ M 0).eigenspace (h + n)) : ℤ)) *
        ∏ k ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)) ^ l.length) = if d = 0 then 1 else 0 := by
  rw [← euler_partition_pow l.length hd]
  refine congrArg (fun s => PowerSeries.coeff d (s * _)) (PowerSeries.ext fun n => ?_)
  -- the coefficients of `finrank_eigenspace_generic` as integers
  have h1 := congrArg (PowerSeries.coeff n) (map_pow (PowerSeries.map (Nat.castRingHom ℤ))
    (PowerSeries.mk fun m => Fintype.card (Nat.Partition m)) l.length)
  rw [PowerSeries.coeff_map, ← (finrank_eigenspace_generic hε hl hM hv hv0 hω hh n).2] at h1
  rw [PowerSeries.coeff_mk]
  exact h1.trans (by congr 2)

/-- **Generic modules are faithful modules of the corner algebras.** Let `l` be a list of pairs `(i, x)`: for every pair
there is a boson of the kind `i` with the position `x`. Suppose that no two positions differ by an element of
`ℤε₁ + ℤε₂`. Let `Nᵢ` be the number of the bosons of the kind `i`. Let `M` be an irreducible module with a highest
weight vector and with the function `∏ (u - x - εᵢ)/(u - x)`. Then the annihilator of `M` is the ideal of the box
`(N₁, N₂, N₃)`, that is the kernel of the homomorphism from `W_{1+∞}` to `Y_{N₁N₂N₃}` (`ker_corner`). -/
theorem annihilator_generic (hε : LinearIndependent ℚ ![ε₁, ε₂]) {l : List (Fin 3 × K)}
    (hl : l.Pairwise fun s t => ∀ m n : ℤ, t.2 ≠ s.2 + (m * ε₁ + n * ε₂)) {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {ω : ℕ → K} {v : M}
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) (hω : HasZerosPoles (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω)
      (l.map fun s => (s.2 + ![ε₁, ε₂, eps₃ ε₁ ε₂] s.1, s.2))) :
    annihilator K (W1Inf K ε₁ ε₂ ψ) M = boxIdeal hε ψ (kinds l) := by
  have hσ := sigma₃_ne_zero_of_independent hε
  have hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ (kinds l) = 0 := by
    simpa only [highestPsi_zero] using level_of_mem_bosonNumbers ⟨l, rfl, hω⟩
  -- compare `M` with the irreducible module `P` and with the Fock module `F`, which have the same function
  obtain ⟨P, hP, h1, h2, -⟩ := exists_irreducible_generic hε hl hψ
  obtain ⟨F, h3, h4⟩ := exists_fock hε l hψ
  have h5 : P.weights = ω := highestPsi_injective ε₁ ε₂ ψ (h1.unique hσ hω)
  have h6 : F.weights = ω := highestPsi_injective ε₁ ε₂ ψ (h3.unique hσ hω)
  exact le_antisymm ((hv.annihilator_le hv0 (h5 ▸ P.isHighestWeight) P.vector_ne_zero hP).trans h2)
    (h4.trans ((h6 ▸ F.isHighestWeight).annihilator_le F.vector_ne_zero hv hv0 hM))

end W1Infinity.W1Inf
