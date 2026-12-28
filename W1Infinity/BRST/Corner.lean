module

public import W1Infinity.BRST.CornerQuotient
public import W1Infinity.BRST.CosetCohomology
public import W1Infinity.BRST.CosetQuotients

import W1Infinity.SimpleQuotient

/-!
# The corner algebras by BRST reduction, for `|N - M| ≤ 1`

Gaiotto and Rapčák (arXiv:1703.00982) define the algebra `Y_{L,M,N}[Ψ]` as the BRST reduction of
`V^Ψ(𝔤𝔩(N|L)) ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` by the diagonal `𝔤𝔩(m|L)`, `m = min(M, N)`. For `N > M` the first factor and for
`N < M` the second factor is replaced by its Drinfeld-Sokolov reduction, which is trivial for `|N - M| = 1`. For
`N = M` one adds symplectic bosons and fermions `Sb`. In this library `Y_{N₁N₂N₃}`, with `(N₁, N₂, N₃) = (L, M, N)`, is
defined by free fields: `YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃` is the image of `W_{1+∞}` in `N₁ + N₂ + N₃` free bosons. This
file contains the proof that the two definitions agree for all irrational `Ψ = -ε₂/ε₁` in the cases without a
Drinfeld-Sokolov reduction. Let `p` be the list of the parities of the indices of the gauge algebra.

* `Y_{L,N,N}` is the coset `Com(𝔤𝔩(N|L), V^Ψ(𝔤𝔩(N|L)) ⊗ Sb)` (`exists_YAlgebra_equiv_cornerCoset`) and the cohomology
  `matterH0 p Ψ` (`exists_YAlgebra_equiv_matterH0`). For `N = 0` see Arakawa, Creutzig, Linshaw, arXiv:1801.03822.
* `Y_{L,M,M+1}` is the coset `Com(𝔤𝔩(M|L), V^Ψ(𝔤𝔩(M+1|L)))` (`exists_YAlgebra_equiv_oneCoset`) and the BRST cohomology
  `oneH0 p Ψ` (`exists_YAlgebra_equiv_oneH0`).
* `Y_{L,N+1,N}` is the coset `Com(𝔤𝔩(N|L), V^{1-Ψ}(𝔤𝔩(N+1|L)))` (`exists_YAlgebra_equiv_oneCoset'`) and the BRST
  cohomology `oneH0 p (1 - Ψ)` (`exists_YAlgebra_equiv_oneH0'`).

All `L`, `M ≥ 0` are allowed (`nonempty_YAlgebra_equiv_matterH0`, `nonempty_YAlgebra_equiv_oneH0`,
`nonempty_YAlgebra_equiv_oneH0'`), also the case of three labels different from zero. The isomorphisms are explicit on
the generators `J`, `T`, `V` of `W_{1+∞}`: they map `ε₁J`, `T`, `V/ε₁` to the vectors `cosetJ`, `cosetT`, `cosetV`
(`oneJ`, `oneT`, `oneV`). In all other ghost numbers the BRST cohomology vanishes (`matterCohomology_eq_zero`,
`oneCohomology_eq_zero`).

*Proof.* The cosets are quotients of `W_{1+∞}(1, -Ψ)` by the ideals of the boxes (`exists_coset_hom`,
`exists_one_hom`). So they are corner algebras (`exists_YAlgebra_equiv_of_hom`). The case `N = M - 1` follows from
`N = M + 1` by the exchange of `ε₂` and `ε₃`, under which `Ψ` becomes `1 - Ψ` (`exists_YAlgebra_equiv_of_hom'`). The
BRST cohomology is the coset by `matterCosetEquiv` and `oneCosetEquiv`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.Fock VertexSuperAlgebra LinearOPE W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K]

section Corner

variable {Ψ : K} {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0)

/-! ### The cosets -/

variable (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)

include hΨ in
/-- **The coset for `N = M` is the corner algebra `Y_{L,N,N}`**: for `Ψ = -ε₂/ε₁` irrational the commutant of
`𝔤𝔩(N|L)` in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` is isomorphic to `Y_{L,N,N}`. The isomorphism maps `ε₁J`, `T`, `V/ε₁` to the explicit
vectors `cosetJ`, `cosetT`, `cosetV`. -/
theorem exists_YAlgebra_equiv_cornerCoset (e : Ψ = -ε₂ / ε₁) {n : ℕ} (p : Fin n → Parity) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p) (evenCount p)) (cornerCoset p Ψ).carrier,
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _))).1 = (ε₁ : K)⁻¹ • cosetJ p Ψ ∧
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _))).1 = cosetT p Ψ ∧
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _))).1 = (ε₁ : K) • cosetV p Ψ := by
  have hε := linearIndependent_of_irrational hΨ
  obtain ⟨φ, j, t, v, k, hs⟩ := exists_coset_hom hΨ hε p rfl
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_of_hom h e hε φ hs k
  exact ⟨f, by rw [fJ, j]; rfl, by rw [fT, t], by rw [fV, v]; rfl⟩

include hΨ in
/-- **The coset for `N = M + 1` is the corner algebra `Y_{L,M,M+1}`**: for `Ψ = -ε₂/ε₁` irrational the commutant of
`𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))` is isomorphic to `Y_{L,M,M+1}`. -/
theorem exists_YAlgebra_equiv_oneCoset (e : Ψ = -ε₂ / ε₁) {n : ℕ} (p : Fin n → Parity) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p) (evenCount p + 1)) (oneCoset p Ψ).carrier,
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _))).1 = (ε₁ : K)⁻¹ • oneJ p Ψ ∧
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _))).1 = oneT p Ψ ∧
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _))).1 = (ε₁ : K) • oneV p Ψ := by
  have hε := linearIndependent_of_irrational hΨ
  obtain ⟨φ, j, t, v, k, hs⟩ := exists_one_hom hΨ hε p rfl
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_of_hom h e hε φ hs k
  exact ⟨f, by rw [fJ, j]; rfl, by rw [fT, t], by rw [fV, v]; rfl⟩

include hΨ in
/-- **The case `N = M - 1`**: for `Ψ = -ε₂/ε₁` irrational the commutant of `𝔤𝔩(N|L)` in `V^{1-Ψ}(𝔤𝔩(N+1|L))` is
isomorphic to `Y_{L,N+1,N}`. This is the case `N = M + 1` after the exchange of `ε₂` and `ε₃`. -/
theorem exists_YAlgebra_equiv_oneCoset' (e : Ψ = -ε₂ / ε₁) {n : ℕ} (p : Fin n → Parity) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p + 1) (evenCount p))
        (oneCoset p (1 - Ψ)).carrier,
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _))).1 = (ε₁ : K)⁻¹ • oneJ p (1 - Ψ) ∧
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _))).1 = oneT p (1 - Ψ) ∧
      (f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _))).1 = (ε₁ : K) • oneV p (1 - Ψ) := by
  have hΨ' := one_sub_irrational hΨ
  have hε' := linearIndependent_of_irrational hΨ'
  obtain ⟨φ, j, t, v, k, hs⟩ := exists_one_hom hΨ' hε' p rfl
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_of_hom' h e (linearIndependent_of_irrational hΨ) hε' φ hs k
  exact ⟨f, by rw [fJ, j]; rfl, by rw [fT, t], by rw [fV, v]; rfl⟩

/-! ### The BRST cohomology -/

include hΨ in
/-- **The BRST definition of `Y_{L,N,N}` agrees with the free field definition.** Let `Ψ = -ε₂/ε₁` be irrational. The
BRST cohomology of `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb ⊗ V^{1-Ψ}(𝔤𝔩(N|L))` relative to the diagonal `𝔤𝔩(N|L)`, in the ghost number
zero, is isomorphic to `Y_{L,N,N}`. The isomorphism maps `ε₁J`, `T`, `V/ε₁` to the classes of `v ⊗ 1 ⊗ 1` for
`v = cosetJ, cosetT, cosetV`. The cohomology in the other ghost numbers vanishes (`matterCohomology_eq_zero`). -/
theorem exists_YAlgebra_equiv_matterH0 (e : Ψ = -ε₂ / ε₁) {n : ℕ} (p : Fin n → Parity) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p) (evenCount p)) (matterH0 p Ψ),
      f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _)) = (ε₁ : K)⁻¹ • matterCosetHom p Ψ Set.univ ⟨_, cosetJ_mem p⟩ ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) = matterCosetHom p Ψ Set.univ ⟨_, cosetT_mem p⟩ ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _)) = (ε₁ : K) • matterCosetHom p Ψ Set.univ ⟨_, cosetV_mem p⟩ := by
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_cornerCoset h hΨ e p
  refine ⟨f.trans (matterCosetEquiv p hΨ), ?_, ?_, ?_⟩
  · rw [← map_smul]
    exact congrArg (matterCosetHom p Ψ Set.univ) (Subtype.ext fJ)
  · exact congrArg (matterCosetHom p Ψ Set.univ) (Subtype.ext fT)
  · rw [← map_smul]
    exact congrArg (matterCosetHom p Ψ Set.univ) (Subtype.ext fV)

include hΨ in
/-- **The BRST definition of `Y_{L,M,M+1}` agrees with the free field definition.** Let `Ψ = -ε₂/ε₁` be irrational.
The BRST cohomology of `V^Ψ(𝔤𝔩(M+1|L)) ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` relative to the diagonal `𝔤𝔩(M|L)`, in the ghost number
zero, is isomorphic to `Y_{L,M,M+1}`. The isomorphism maps `ε₁J`, `T`, `V/ε₁` to the classes of `v ⊗ 1 ⊗ 1` for
`v = oneJ, oneT, oneV`. The cohomology in the other ghost numbers vanishes (`oneCohomology_eq_zero`). -/
theorem exists_YAlgebra_equiv_oneH0 (e : Ψ = -ε₂ / ε₁) {n : ℕ} (p : Fin n → Parity) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p) (evenCount p + 1)) (oneH0 p Ψ),
      f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _)) = (ε₁ : K)⁻¹ • oneCosetHom p Ψ Set.univ ⟨_, oneJ_mem p⟩ ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) = oneCosetHom p Ψ Set.univ ⟨_, oneT_mem p⟩ ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _)) = (ε₁ : K) • oneCosetHom p Ψ Set.univ ⟨_, oneV_mem p⟩ := by
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_oneCoset h hΨ e p
  refine ⟨f.trans (oneCosetEquiv p hΨ), ?_, ?_, ?_⟩
  · rw [← map_smul]
    exact congrArg (oneCosetHom p Ψ Set.univ) (Subtype.ext fJ)
  · exact congrArg (oneCosetHom p Ψ Set.univ) (Subtype.ext fT)
  · rw [← map_smul]
    exact congrArg (oneCosetHom p Ψ Set.univ) (Subtype.ext fV)

include hΨ in
/-- **The BRST definition of `Y_{L,N+1,N}` agrees with the free field definition.** Let `Ψ = -ε₂/ε₁` be irrational.
The BRST cohomology of `V^Ψ(𝔤𝔩(N|L)) ⊗ V^{1-Ψ}(𝔤𝔩(N+1|L))` relative to the diagonal `𝔤𝔩(N|L)`, in the ghost number
zero, is isomorphic to `Y_{L,N+1,N}`. The isomorphism maps `ε₁J`, `T`, `V/ε₁` to the classes of `v ⊗ 1 ⊗ 1` for
`v = oneJ, oneT, oneV`, at the level `1 - Ψ`. -/
theorem exists_YAlgebra_equiv_oneH0' (e : Ψ = -ε₂ / ε₁) {n : ℕ} (p : Fin n → Parity) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h (oddCount p) (evenCount p + 1) (evenCount p)) (oneH0 p (1 - Ψ)),
      f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _)) = (ε₁ : K)⁻¹ • oneCosetHom p (1 - Ψ) Set.univ ⟨_, oneJ_mem p⟩ ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) = oneCosetHom p (1 - Ψ) Set.univ ⟨_, oneT_mem p⟩ ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _)) = (ε₁ : K) • oneCosetHom p (1 - Ψ) Set.univ ⟨_, oneV_mem p⟩ := by
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_oneCoset' h hΨ e p
  refine ⟨f.trans (oneCosetEquiv p (one_sub_irrational hΨ)), ?_, ?_, ?_⟩
  · rw [← map_smul]
    exact congrArg (oneCosetHom p (1 - Ψ) Set.univ) (Subtype.ext fJ)
  · exact congrArg (oneCosetHom p (1 - Ψ) Set.univ) (Subtype.ext fT)
  · rw [← map_smul]
    exact congrArg (oneCosetHom p (1 - Ψ) Set.univ) (Subtype.ext fV)

end Corner

/-! ### All labels

For every pair of numbers `M`, `L` there is a list of parities with `M` even and `L` odd indices. So the theorems
above apply to all corner algebras `Y_{L,N,N}`, `Y_{L,M,M+1}`, `Y_{L,N+1,N}`. -/

/-- The parities of `M` even indices, followed by `L` odd indices. -/
def blockParity (M L : ℕ) : Fin (M + L) → Parity := Fin.append (fun _ => .even) fun _ => .odd

/-- The number of the even indices of `blockParity M L` is `M`. -/
@[simp] theorem evenCount_blockParity (M L : ℕ) : evenCount (blockParity M L) = M := by
  rw [evenCount, Finset.card_filter, Fin.sum_univ_add]
  simp [blockParity]

/-- The number of the odd indices of `blockParity M L` is `L`. -/
@[simp] theorem oddCount_blockParity (M L : ℕ) : oddCount (blockParity M L) = L := by
  rw [oddCount, Finset.card_filter, Fin.sum_univ_add]
  simp [blockParity]

section Labels

variable {Ψ : K} {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0) (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (e : Ψ = -ε₂ / ε₁)
include hΨ e

/-- **`Y_{L,N,N}` is the BRST reduction** of `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb ⊗ V^{1-Ψ}(𝔤𝔩(N|L))` by `𝔤𝔩(N|L)`, for all `L`, `N` and
all irrational `Ψ = -ε₂/ε₁`. -/
theorem nonempty_YAlgebra_equiv_matterH0 (L N : ℕ) :
    Nonempty (VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h L N N) (matterH0 (blockParity N L) Ψ)) := by
  obtain ⟨f, -⟩ := exists_YAlgebra_equiv_matterH0 h hΨ e (blockParity N L)
  rw [evenCount_blockParity, oddCount_blockParity] at f
  exact ⟨f⟩

/-- **`Y_{L,M,M+1}` is the BRST reduction** of `V^Ψ(𝔤𝔩(M+1|L)) ⊗ V^{1-Ψ}(𝔤𝔩(M|L))` by `𝔤𝔩(M|L)`, for all `L`, `M` and
all irrational `Ψ = -ε₂/ε₁`. -/
theorem nonempty_YAlgebra_equiv_oneH0 (L M : ℕ) :
    Nonempty (VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h L M (M + 1)) (oneH0 (blockParity M L) Ψ)) := by
  obtain ⟨f, -⟩ := exists_YAlgebra_equiv_oneH0 h hΨ e (blockParity M L)
  rw [evenCount_blockParity, oddCount_blockParity] at f
  exact ⟨f⟩

/-- **`Y_{L,N+1,N}` is the BRST reduction** of `V^Ψ(𝔤𝔩(N|L)) ⊗ V^{1-Ψ}(𝔤𝔩(N+1|L))` by `𝔤𝔩(N|L)`, for all `L`, `N` and
all irrational `Ψ = -ε₂/ε₁`. -/
theorem nonempty_YAlgebra_equiv_oneH0' (L N : ℕ) :
    Nonempty (VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h L (N + 1) N) (oneH0 (blockParity N L) (1 - Ψ))) := by
  obtain ⟨f, -⟩ := exists_YAlgebra_equiv_oneH0' h hΨ e (blockParity N L)
  rw [evenCount_blockParity, oddCount_blockParity] at f
  exact ⟨f⟩

end Labels

end W1Infinity.BRST
