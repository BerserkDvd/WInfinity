module

public import W1Infinity.BRST.Corner
public import W1Infinity.BRST.Hook.HookCohomology
public import W1Infinity.BRST.Hook.Quotient

import W1Infinity.SimpleQuotient

/-!
# The corner algebras by Drinfeld-Sokolov and BRST reduction

Let `Ψ = -ε₂/ε₁` be irrational, `n ≥ 1`, and `N = M + n`. Gaiotto and Rapčák (arXiv:1703.00982) define `Y_{L,M,N}[Ψ]`
as the BRST reduction of `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` by the diagonal `𝔤𝔩(M|L)`, where `W` is the Drinfeld-Sokolov reduction
of `V^Ψ(𝔤𝔩(N|L))` for the nilpotent element with one Jordan block of the size `n`.

* The coset `Com(𝔤𝔩(M|L), W)` is isomorphic to `Y_{L,M,M+n}` (`exists_YAlgebra_equiv_hookCoset`). For the level `1 - Ψ`
  in place of `Ψ` it is isomorphic to `Y_{L,M+n,M}` (`exists_YAlgebra_equiv_hookCoset'`).
* The BRST reduction is isomorphic to `Y_{L,M,M+n}` (`exists_YAlgebra_equiv_hookBRSTH0`), for all numbers `L`, `M` and
  `n ≥ 1` (`nonempty_YAlgebra_equiv_hookBRSTH0`). In the same way the BRST reduction of `V^Ψ(𝔤𝔩(N|L)) ⊗ W'` by
  `𝔤𝔩(N|L)`, where `W'` is the Drinfeld-Sokolov reduction of `V^{1-Ψ}(𝔤𝔩(N+n|L))`, is isomorphic to `Y_{L,N+n,N}`
  (`nonempty_YAlgebra_equiv_hookBRSTH0'`).

Here `Y_{N₁N₂N₃}`, `(N₁, N₂, N₃) = (L, M, N)`, is the algebra `YAlgebra` that is defined by free fields. The
isomorphisms are explicit on the generators `J`, `T`, `V`. The class of the conformal vector `T` in the BRST cohomology
is the class of the total conformal vector of the BRST complex (`exists_YAlgebra_equiv_totalStress` in
`W1Infinity.BRST.Hook.HookCosetStress`). All results hold for every column `q = 0, …, n-1` of the indices of `𝔤𝔩(M|L)`.
The choice of the column is the choice of a good grading for the nilpotent element.

*Proof.* The coset is the quotient of `W_{1+∞}(1, -Ψ)` by the ideal of the box `(L, M, M + n)` (`exists_hook_hom`), so
it is a corner algebra (`exists_YAlgebra_equiv_of_hom`, `exists_YAlgebra_equiv_of_hom'`). The BRST cohomology is the
coset by `hookCosetEquiv`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0)
  (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (e : Ψ = -ε₂ / ε₁)
include hΨ e

/-- **The coset of the Drinfeld-Sokolov reduction is the corner algebra `Y_{L,M,M+n}`**, for irrational `Ψ = -ε₂/ε₁`.
The isomorphism maps `ε₁J`, `T`, `V/ε₁` to the explicit fields `hookField p q Ψ`. -/
theorem exists_YAlgebra_equiv_hookCoset {k n : ℕ} (p : Fin k → Parity) (q : Fin n) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p) (evenCount p + n)) (hookCoset p q Ψ).carrier,
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _))).1 = (ε₁ : K)⁻¹ • hookField p q Ψ 0 ∧
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _))).1 = hookField p q Ψ 1 ∧
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _))).1 = (ε₁ : K) • hookField p q Ψ 2 := by
  have hε := linearIndependent_of_irrational hΨ
  obtain ⟨φ, hl, k, hs⟩ := exists_hook_hom p q hΨ hε
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_of_hom h e hε φ hs k
  exact ⟨f, by rw [fJ, ← hl 0]; rfl, by rw [fT, ← hl 1]; rfl, by rw [fV, ← hl 2]; rfl⟩

/-- **The exchange of `M` and `N`**: for irrational `Ψ = -ε₂/ε₁` the coset of the Drinfeld-Sokolov reduction at the
level `1 - Ψ` is the corner algebra `Y_{L,M+n,M}`. -/
theorem exists_YAlgebra_equiv_hookCoset' {k n : ℕ} (p : Fin k → Parity) (q : Fin n) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p + n) (evenCount p))
        (hookCoset p q (1 - Ψ)).carrier,
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _))).1 = (ε₁ : K)⁻¹ • hookField p q (1 - Ψ) 0 ∧
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _))).1 = hookField p q (1 - Ψ) 1 ∧
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _))).1 = (ε₁ : K) • hookField p q (1 - Ψ) 2 := by
  have hΨ' := one_sub_irrational hΨ
  have hε' := linearIndependent_of_irrational hΨ'
  obtain ⟨φ, hl, k, hs⟩ := exists_hook_hom p q hΨ' hε'
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_of_hom' h e (linearIndependent_of_irrational hΨ) hε' φ hs k
  exact ⟨f, by rw [fJ, ← hl 0]; rfl, by rw [fT, ← hl 1]; rfl, by rw [fV, ← hl 2]; rfl⟩

/-! ### The BRST cohomology -/

/-- **The BRST definition of `Y_{L,M,N}` agrees with the free field definition, for `N = M + n`, `n ≥ 1`.** Let
`Ψ = -ε₂/ε₁` be irrational, and let `W` be the Drinfeld-Sokolov reduction of `V^Ψ(𝔤𝔩(M+n|L))`. The BRST cohomology of
`W ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` relative to the diagonal `𝔤𝔩(M|L)`, in the ghost number zero, is isomorphic to `Y_{L,M,M+n}`.
The isomorphism maps `ε₁J`, `T`, `V/ε₁` to the classes of the fields `hookField p q Ψ`. The cohomology in the other
ghost numbers vanishes (`hookBRSTCohomology_eq_zero`). -/
theorem exists_YAlgebra_equiv_hookBRSTH0 {k n : ℕ} (p : Fin k → Parity) (q : Fin n) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p) (evenCount p + n)) (hookBRSTH0 p q Ψ),
      f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _)) = (ε₁ : K)⁻¹ • hookCosetHom p q Ψ Set.univ
        ⟨_, hookField_mem p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0⟩ ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) = hookCosetHom p q Ψ Set.univ
        ⟨_, hookField_mem p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 1⟩ ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _)) = (ε₁ : K) • hookCosetHom p q Ψ Set.univ
        ⟨_, hookField_mem p q (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 2⟩ := by
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_hookCoset h hΨ e p q
  refine ⟨f.trans (hookCosetEquiv p q hΨ), ?_, ?_, ?_⟩
  · rw [← map_smul]
    exact congrArg (hookCosetHom p q Ψ Set.univ) (Subtype.ext fJ)
  · exact congrArg (hookCosetHom p q Ψ Set.univ) (Subtype.ext fT)
  · rw [← map_smul]
    exact congrArg (hookCosetHom p q Ψ Set.univ) (Subtype.ext fV)

/-- **`Y_{L,M,M+n}` is the BRST reduction** of `W ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` by `𝔤𝔩(M|L)`, where `W` is the Drinfeld-Sokolov
reduction of `V^Ψ(𝔤𝔩(M+n|L))`, for all `L`, `M`, `n ≥ 1` and all irrational `Ψ = -ε₂/ε₁`. -/
theorem nonempty_YAlgebra_equiv_hookBRSTH0 (L M : ℕ) {n : ℕ} (q : Fin n) :
    Nonempty (VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h L M (M + n)) (hookBRSTH0 (blockParity M L) q Ψ)) := by
  obtain ⟨f, -⟩ := exists_YAlgebra_equiv_hookBRSTH0 h hΨ e (blockParity M L) q
  rw [evenCount_blockParity, oddCount_blockParity] at f
  exact ⟨f⟩

/-- **`Y_{L,N+n,N}` is the BRST reduction** of `V^Ψ(𝔤𝔩(N|L)) ⊗ W` by `𝔤𝔩(N|L)`, where `W` is the Drinfeld-Sokolov
reduction of `V^{1-Ψ}(𝔤𝔩(N+n|L))`, for all `L`, `N`, `n ≥ 1` and all irrational `Ψ = -ε₂/ε₁`. -/
theorem nonempty_YAlgebra_equiv_hookBRSTH0' (L N : ℕ) {n : ℕ} (q : Fin n) :
    Nonempty (VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h L (N + n) N) (hookBRSTH0 (blockParity N L) q (1 - Ψ))) := by
  obtain ⟨f, -⟩ := exists_YAlgebra_equiv_hookCoset' h hΨ e (blockParity N L) q
  rw [evenCount_blockParity, oddCount_blockParity] at f
  exact ⟨f.trans (hookCosetEquiv (blockParity N L) q (one_sub_irrational hΨ))⟩

end W1Infinity.BRST.Hook
