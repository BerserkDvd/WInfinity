module

public import W1Infinity.Foundation.Eigenspaces
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import W1Infinity.Yangian.TensorAction

import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import W1Infinity.Yangian.IrreducibleModule
import W1Infinity.Yangian.Levels

/-!
# Joint eigenvectors in tensor products

Let `M` and `N` be modules of `W_{1+∞}` of the levels `ψ` and `χ` over a field that contains `ℚ`, let `J₀ = 0` on both,
and let `N` be the sum of the eigenspaces `N_j` of `L₀` with the eigenvalues `j = 0, 1, 2, …`. This file determines the
leading part of the operators `ψ_n` on the module `M ⊗ N` of level `ψ + χ` with respect to the energy `j` of the second
factor, and draws a conclusion about their joint eigenvectors. Put `N_{≥k} = ⨁_{j ≥ k} N_j`.

* `TensorSpectrum.yangianPsi_sub_mem`: up to an operator that maps `M ⊗ N_{≥k}` to `M ⊗ N_{≥k+1}` for all `k`,

  `ψ_n ≡ ψ_n ⊗ 1 + 1 ⊗ ψ̃_n + σ₃ ∑_{i<n} ψ_i ⊗ ψ̃_{n-1-i}`,  `ψ̃_n = ∑ₖ C(n,k) (-σ₃ψ)^{n-k} ψ_k`.

  In terms of the generating function `ψ(u) = 1 + σ₃ ∑ₙ ψ_n u^{-n-1}` this says that the leading part of `ψ(u)` is
  `ψ_M(u) ⊗ ψ_N(u + σ₃ψ)`.
* `W1Inf.exists_joint_eigenvector_of_tensor`: let `y ≠ 0` be a joint eigenvector of the `ψ_n`, and let it be a
  combination of vectors `m_i ⊗ z` with linearly independent joint eigenvectors `m_i ∈ M`. Then the eigenvalues of `y`
  are those of `ξ(u) ζ(u + σ₃ψ)`, where `ξ` belongs to one of the `m_i` and `ζ` to a joint eigenvector in `N`.

## The proof

The operators that map `M ⊗ N_{≥k}` to `M ⊗ N_{≥k+d}` for all `k` are said to raise the energy by `d`
(`TensorSpectrum.raising`, `TensorSpectrum.tensorGE`). For a product the numbers `d` add up. The formula for `t` on a
tensor product (`yangianT_tmul`) says that

`t ≡ t ⊗ 1 + 1 ⊗ (t - σ₃ψL₀) + σ₃ J₁ ⊗ J₋₁`

up to an operator that raises the energy by `2`. With `e_{n+1} = [t, e_n]` one obtains by induction

`e_n ≡ e_n ⊗ 1 + 1 ⊗ g_n + σ₃ ∑_{i<n} ψ_i ⊗ g_{n-1-i}`,  `g_n = ∑ₖ C(n,k) (-σ₃ψ)^{n-k} e_k`,

with the same precision (`TensorSpectrum.yangianE_sub_mem`). Here `[t - σ₃ψL₀, g_n] = g_{n+1}` on `N`, the sum comes
from `[J₁, e_n] = ψ_n` on `M`, and the products of two operators `g` raise the energy by `2`. The operator `f₀` lowers
the energy by `1`. So `ψ_n = [e_n, f₀]` is known up to an operator that raises the energy by `1`.

Now write `y = ∑ m_i ⊗ z_{ij}` with `z_{ij} ∈ N_j`, and let `z = z_{ij} ≠ 0` be a component of the smallest energy `j`
that occurs. The part of the equation `ψ_n y = η_n y` in `m_i ⊗ N_j` is

`(ξ_n + ψ̃_n + σ₃ ∑_{k<n} ξ_k ψ̃_{n-1-k}) z = η_n z`,

where the `ξ_n` are the eigenvalues of `m_i` (`TensorSpectrum.exists_leading_eigenvector`). By induction on `n` it
follows that `z` is an eigenvector of all `ψ̃_n`, and then of all `ψ_n` (`TensorSpectrum.exists_eigenvalues`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TensorSpectrum

open Finset (range)
open TensorProduct (map)

/-! ### Operators that raise a filtration -/

section Filtration

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] {F : ℤ → Submodule K X} {c d e : ℤ}
  {A B : Module.End K X}

/-- The operators `A` with `A(F_k) ⊆ F_{k+d}` for all `k`, for a family of subspaces `F_k`, `k ∈ ℤ`. -/
def raising (F : ℤ → Submodule K X) (d : ℤ) : Submodule K (Module.End K X) :=
  ⨅ k, Submodule.compatibleMaps (F k) (F (k + d))

/-- The definition: `A(F_k) ⊆ F_{k+d}` for all `k`. -/
theorem mem_raising : A ∈ raising F d ↔ ∀ k, ∀ w ∈ F k, A w ∈ F (k + d) := by
  simp only [raising, Submodule.mem_iInf]
  rfl

/-- If the `F_k` are decreasing, then an operator that raises by `d` also raises by every `c ≤ d`. -/
theorem raising_mono (hF : Antitone F) (h : c ≤ d) : raising F d ≤ raising F c := fun _ hA =>
  mem_raising.mpr fun k w hw => hF (by omega) (mem_raising.mp hA k w hw)

/-- The identity raises by `0`. -/
theorem one_mem_raising : 1 ∈ raising F 0 := mem_raising.mpr fun k w hw => by rwa [add_zero]

/-- If `A` raises by `c` and `B` by `d`, then `AB` raises by `c + d`. -/
theorem mul_mem_raising (hA : A ∈ raising F c) (hB : B ∈ raising F d) (h : c + d = e) : A * B ∈ raising F e :=
  mem_raising.mpr fun k w hw => by
    have h1 := mem_raising.mp hA _ _ (mem_raising.mp hB k w hw)
    rwa [show k + d + c = k + e by omega] at h1

/-- If `A` raises by `c` and `B` by `d`, then `[A, B]` raises by `c + d`. -/
theorem lie_mem_raising (hA : A ∈ raising F c) (hB : B ∈ raising F d) (h : c + d = e) : ⁅A, B⁆ ∈ raising F e :=
  sub_mem (mul_mem_raising hA hB h) (mul_mem_raising hB hA ((add_comm d c).trans h))

end Filtration

/-! ### The energy in the second factor -/

section Energy

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {L b : Module.End K N}
  {k d : ℤ} {z : N}

/-- The subspace `N_{≥k}` of `N`: the sum of the eigenspaces of `L` with the eigenvalues `j ∈ ℕ`, `j ≥ k`. -/
def energyGE (L : Module.End K N) (k : ℤ) : Submodule K N := ⨆ j : {j : ℕ // k ≤ (j : ℤ)}, L.eigenspace ((j : ℕ) : K)

/-- An eigenvector of `L` with the eigenvalue `j ≥ k` lies in `N_{≥k}`. -/
theorem mem_energyGE {j : ℕ} (hj : k ≤ j) (hz : L z = (j : K) • z) : z ∈ energyGE L k :=
  Submodule.mem_iSup_of_mem (⟨j, hj⟩ : {j : ℕ // k ≤ (j : ℤ)}) (Module.End.mem_eigenspace_iff.mpr hz)

/-- The subspaces `N_{≥k}` are decreasing. -/
theorem energyGE_antitone : Antitone (energyGE L) := fun _ _ h =>
  iSup_le fun j _ hz => mem_energyGE (h.trans j.2) (Module.End.mem_eigenspace_iff.mp hz)

/-- `N_{≥k} = N` for `k ≤ 0`, if `N` is the sum of the eigenspaces of `L` with the eigenvalues `0, 1, 2, …`. -/
theorem energyGE_eq_top (hL : ⨆ j : ℕ, L.eigenspace (j : K) = ⊤) (hk : k ≤ 0) : energyGE L k = ⊤ :=
  top_le_iff.mp (hL ▸ iSup_le fun j _ hz => mem_energyGE (by omega) (Module.End.mem_eigenspace_iff.mp hz))

/-- If `[L, b] = d b`, then `b` raises the energy by `d`. -/
theorem mem_raising_of_lie (hL : ⨆ j : ℕ, L.eigenspace (j : K) = ⊤) (hb : ⁅L, b⁆ = (d : K) • b) :
    b ∈ raising (energyGE L) d := by
  refine mem_raising.mpr fun k => show energyGE L k ≤ (energyGE L (k + d)).comap b from iSup_le fun j z hz => ?_
  have h1 : L (b z) = ((j : ℕ) + d : K) • b z := by
    have h2 := LinearMap.congr_fun hb z
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, Module.End.mem_eigenspace_iff.mp hz,
      map_smul, LinearMap.smul_apply, sub_eq_iff_eq_add] at h2
    rw [h2]; module
  have hj := j.2
  rcases le_or_gt 0 ((j : ℕ) + d) with h | h
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h
    refine mem_energyGE (j := i) (by omega) (h1.trans ?_)
    congr 1; exact_mod_cast congrArg (Int.cast (R := K)) hi
  · rw [Submodule.mem_comap, energyGE_eq_top hL (by omega)]
    exact Submodule.mem_top

/-- The subspace `M ⊗ N_{≥k}` of `M ⊗ N`. -/
def tensorGE (M : Type*) [AddCommGroup M] [Module K M] (L : Module.End K N) (k : ℤ) : Submodule K (M ⊗[K] N) :=
  Submodule.map₂ (TensorProduct.mk K M N) ⊤ (energyGE L k)

/-- If `z ∈ N_{≥k}`, then `x ⊗ z ∈ M ⊗ N_{≥k}`. -/
theorem tmul_mem_tensorGE (x : M) (hz : z ∈ energyGE L k) : x ⊗ₜ z ∈ tensorGE M L k :=
  Submodule.apply_mem_map₂ (TensorProduct.mk K M N) Submodule.mem_top hz

/-- The subspaces `M ⊗ N_{≥k}` are decreasing. -/
theorem tensorGE_antitone : Antitone (tensorGE M L) := fun _ _ h => Submodule.map₂_le_map₂_right (energyGE_antitone h)

/-- To show that an operator on `M ⊗ N` raises the energy by `d`, it is enough to consider the vectors `x ⊗ z`. -/
theorem mem_raising_tensorGE {A : Module.End K (M ⊗[K] N)}
    (h : ∀ (k : ℤ) (x : M), ∀ z ∈ energyGE L k, A (x ⊗ₜ z) ∈ tensorGE M L (k + d)) : A ∈ raising (tensorGE M L) d :=
  mem_raising.mpr fun k => show tensorGE M L k ≤ (tensorGE M L (k + d)).comap A from
    Submodule.map₂_le.mpr fun x _ z hz => h k x z hz

/-- If `b` raises the energy by `d`, then so does `a ⊗ b`. -/
theorem map_mem_raising (a : Module.End K M) (hb : b ∈ raising (energyGE L) d) :
    map a b ∈ raising (tensorGE M L) d :=
  mem_raising_tensorGE fun k x z hz => by
    rw [TensorProduct.map_tmul]
    exact tmul_mem_tensorGE _ (mem_raising.mp hb k z hz)

end Energy

/-! ### The leading part of the operators -/

section Leading

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {L : Module.End K N}
  {t j f : Module.End K M} {e p r : ℕ → Module.End K M} {t' f' : Module.End K N} {g q : ℕ → Module.End K N}
  {T : Module.End K (M ⊗[K] N)} {E : ℕ → Module.End K (M ⊗[K] N)}

/-- `[a, 1] = 0`. -/
theorem lie_one {X : Type*} [AddCommGroup X] [Module K X] (a : Module.End K X) : ⁅a, (1 : Module.End K X)⁆ = 0 :=
  (Commute.one_right a).lie_eq

/-- `[a ⊗ 1, b ⊗ c] = [a, b] ⊗ c`. -/
theorem map_one_lie (a b : Module.End K M) (c : Module.End K N) :
    ⁅(map a 1 : Module.End K (M ⊗[K] N)), map b c⁆ = map ⁅a, b⁆ c :=
  TensorProduct.ext' fun x y => by simp [Ring.lie_def, TensorProduct.sub_tmul]

/-- `[1 ⊗ a, b ⊗ c] = b ⊗ [a, c]`. -/
theorem one_map_lie (a c : Module.End K N) (b : Module.End K M) :
    ⁅(map 1 a : Module.End K (M ⊗[K] N)), map b c⁆ = map b ⁅a, c⁆ :=
  TensorProduct.ext' fun x y => by simp [Ring.lie_def, TensorProduct.tmul_sub]

/-- `[b ⊗ c, a ⊗ 1] = [b, a] ⊗ c`. -/
theorem lie_map_one (a b : Module.End K M) (c : Module.End K N) :
    ⁅(map b c : Module.End K (M ⊗[K] N)), map a 1⁆ = map ⁅b, a⁆ c :=
  TensorProduct.ext' fun x y => by simp [Ring.lie_def, TensorProduct.sub_tmul]

/-- `[b ⊗ c, 1 ⊗ a] = b ⊗ [c, a]`. -/
theorem lie_one_map (a c : Module.End K N) (b : Module.End K M) :
    ⁅(map b c : Module.End K (M ⊗[K] N)), map 1 a⁆ = map b ⁅c, a⁆ :=
  TensorProduct.ext' fun x y => by simp [Ring.lie_def, TensorProduct.tmul_sub]

/-- The operators `1 ⊗ g_n + ∑_{i < n} p_i ⊗ g_{n-1-i}`. -/
def leading (p : ℕ → Module.End K M) (g : ℕ → Module.End K N) (n : ℕ) : Module.End K (M ⊗[K] N) :=
  map 1 (g n) + ∑ i ∈ range n, map (p i) (g (n - 1 - i))

/-- If the `g_n` raise the energy by `d`, then so do the operators `1 ⊗ g_n + ∑_{i < n} p_i ⊗ g_{n-1-i}`. -/
theorem leading_mem {d : ℤ} (hg : ∀ n, g n ∈ raising (energyGE L) d) (n : ℕ) :
    leading p g n ∈ raising (tensorGE M L) d :=
  add_mem (map_mem_raising _ (hg n)) (Submodule.sum_mem _ fun _ _ => map_mem_raising _ (hg _))

/-- Let `[t, p_n] = 0`, `[t', g_n] = g_{n+1}` and `[j, e_n] = p_n`. For `G_n = 1 ⊗ g_n + ∑_{i < n} p_i ⊗ g_{n-1-i}` it
follows that `[t ⊗ 1 + 1 ⊗ t', G_n] + [j ⊗ g₀, e_n ⊗ 1] = G_{n+1}`. -/
theorem lie_leading (hp : ∀ n, ⁅t, p n⁆ = 0) (hg : ∀ n, ⁅t', g n⁆ = g (n + 1)) (hj : ∀ n, ⁅j, e n⁆ = p n) (n : ℕ) :
    ⁅map t 1 + map 1 t', leading p g n⁆ + ⁅map j (g 0), map (e n) 1⁆ = leading p g (n + 1) := by
  have h : ∑ i ∈ range n, map (p i) (g (n - 1 - i + 1)) = ∑ i ∈ range n, map (p i) (g (n - i)) :=
    Finset.sum_congr rfl fun i hi => by
      rw [show n - 1 - i + 1 = n - i by have := Finset.mem_range.mp hi; omega]
  simp only [leading, add_lie, lie_add, lie_sum, map_one_lie, one_map_lie, lie_map_one, hp, hg, hj, lie_one,
    TensorProduct.map_zero_left, zero_add, h, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self]
  abel

/-- **The leading part of the sequence `E_{n+1} = [T, E_n]`.** Let `T ≡ t ⊗ 1 + 1 ⊗ t' + j ⊗ g₀` up to an operator that
raises the energy by `2`, and let `E₀ = e₀ ⊗ 1 + 1 ⊗ g₀`. Suppose that `t'` preserves the energy and that the `g_n`
raise it by `1`. Let `[t, e_n] = e_{n+1}`, `[j, e_n] = p_n`, `[t, p_n] = 0` and `[t', g_n] = g_{n+1}`. Then
`E_n ≡ e_n ⊗ 1 + 1 ⊗ g_n + ∑_{i < n} p_i ⊗ g_{n-1-i}` with the same precision. -/
theorem sub_leading_mem (hT : T - (map t 1 + map 1 t' + map j (g 0)) ∈ raising (tensorGE M L) 2)
    (ht' : t' ∈ raising (energyGE L) 0) (he : ∀ n, ⁅t, e n⁆ = e (n + 1)) (hj : ∀ n, ⁅j, e n⁆ = p n)
    (hp : ∀ n, ⁅t, p n⁆ = 0) (hg : ∀ n, ⁅t', g n⁆ = g (n + 1)) (hg1 : ∀ n, g n ∈ raising (energyGE L) 1)
    (hE0 : E 0 = map (e 0) 1 + map 1 (g 0)) (hE : ∀ n, ⁅T, E n⁆ = E (n + 1)) (n : ℕ) :
    E n - (map (e n) 1 + leading p g n) ∈ raising (tensorGE M L) 2 := by
  have h1 : ∀ a : Module.End K M, map a (1 : Module.End K N) ∈ raising (tensorGE M L) 0 := fun a =>
    map_mem_raising a one_mem_raising
  have hB : map j (g 0) ∈ raising (tensorGE M L) 1 := map_mem_raising _ (hg1 0)
  have hA : map t 1 + map 1 t' + map j (g 0) ∈ raising (tensorGE M L) 0 :=
    add_mem (add_mem (h1 t) (map_mem_raising _ ht')) (raising_mono tensorGE_antitone zero_le_one hB)
  induction n with
  | zero =>
    rw [hE0, leading, Finset.range_zero, Finset.sum_empty, add_zero, sub_self]
    exact zero_mem _
  | succ n ih =>
    have hG : leading p g n ∈ raising (tensorGE M L) 1 := leading_mem hg1 n
    have hEn : E n ∈ raising (tensorGE M L) 0 := sub_add_cancel (E n) (map (e n) 1 + leading p g n) ▸
      add_mem (raising_mono tensorGE_antitone zero_le_two ih)
        (add_mem (h1 _) (raising_mono tensorGE_antitone zero_le_one hG))
    have h2 : E (n + 1) - (map (e (n + 1)) 1 + leading p g (n + 1)) =
        ⁅T - (map t 1 + map 1 t' + map j (g 0)), E n⁆ +
          ⁅map t 1 + map 1 t' + map j (g 0), E n - (map (e n) 1 + leading p g n)⁆ + ⁅map j (g 0), leading p g n⁆ := by
      rw [← hE, ← he, ← map_one_lie, ← lie_leading hp hg hj]
      simp only [sub_lie, lie_sub, add_lie, lie_add, one_map_lie, lie_one, TensorProduct.map_zero_right]
      abel
    rw [h2]
    exact add_mem (add_mem (lie_mem_raising hT hEn (add_zero 2)) (lie_mem_raising hA ih (zero_add 2)))
      (lie_mem_raising hB hG one_add_one_eq_two)

/-- **The leading part of the commutator with `f ⊗ 1 + 1 ⊗ f'`**, if `f'` lowers the energy by `1` and the `g_n` raise
it by `1`: let `E_n ≡ e_n ⊗ 1 + 1 ⊗ g_n + ∑_{i < n} p_i ⊗ g_{n-1-i}` up to an operator that raises the energy by `2`. If
`[e_n, f] = r_n` and `[g_n, f'] = q_n`, then `[E_n, f ⊗ 1 + 1 ⊗ f'] ≡ r_n ⊗ 1 + 1 ⊗ q_n + ∑_{i < n} p_i ⊗ q_{n-1-i}` up
to an operator that raises it by `1`. -/
theorem lie_sub_leading_mem (hf : ∀ n, ⁅e n, f⁆ = r n) (hf' : ∀ n, ⁅g n, f'⁆ = q n)
    (hf1 : f' ∈ raising (energyGE L) (-1)) (hg1 : ∀ n, g n ∈ raising (energyGE L) 1) {n : ℕ}
    (hE : E n - (map (e n) 1 + leading p g n) ∈ raising (tensorGE M L) 2) :
    ⁅E n, map f 1 + map 1 f'⁆ - (map (r n) 1 + leading p q n) ∈ raising (tensorGE M L) 1 := by
  have h1 : map f (1 : Module.End K N) ∈ raising (tensorGE M L) 0 := map_mem_raising f one_mem_raising
  have hF : map f 1 + map 1 f' ∈ raising (tensorGE M L) (-1) :=
    add_mem (raising_mono tensorGE_antitone (by norm_num) h1) (map_mem_raising _ hf1)
  have h2 : ⁅leading p g n, map 1 f'⁆ = leading p q n := by
    simp only [leading, add_lie, sum_lie, lie_one_map, hf']
  have h3 : ⁅E n, map f 1 + map 1 f'⁆ - (map (r n) 1 + leading p q n) =
      ⁅E n - (map (e n) 1 + leading p g n), map f 1 + map 1 f'⁆ + ⁅leading p g n, map f 1⁆ := by
    rw [← h2, ← hf, ← map_one_lie]
    simp only [sub_lie, lie_add, add_lie, map_one_lie, lie_one, TensorProduct.map_zero_left]
    abel
  rw [h3]
  exact add_mem (lie_mem_raising hE hF (by norm_num)) (lie_mem_raising (leading_mem hg1 n) h1 (add_zero 1))

end Leading

/-! ### The operators of the affine Yangian on a tensor product -/

section Modes

open W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K} {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [VertexModule K (W1Inf K ε₁ ε₂ χ) N]

attribute [local instance] tensorModule

/-- `L₀` commutes with the `ψ_n`. -/
theorem lie_modeL_zero_yangianPsi (n : ℕ) : ⁅modeL ε₁ ε₂ χ N 0, yangianPsi ε₁ ε₂ χ N n⁆ = 0 := by
  have _ : CharZero K := algebraRat.charZero K
  have h := (yangian_relations ε₁ ε₂ χ N).psipsi 2 n
  rw [yangianPsi_two, smul_lie] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- The operators `t' = t - σ₃ψ L₀` and `g_n = ∑ₖ C(n,k) (-σ₃ψ)^{n-k} e_k` satisfy `[t', g_n] = g_{n+1}`. -/
theorem lie_shiftT_shiftE (n : ℕ) : ⁅yangianT ε₁ ε₂ χ N - (sigma₃ ε₁ ε₂ * ψ) • modeL ε₁ ε₂ χ N 0,
      Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianE ε₁ ε₂ χ N) n⁆ =
    Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianE ε₁ ε₂ χ N) (n + 1) := by
  have h : ∀ k, ⁅yangianT ε₁ ε₂ χ N - (sigma₃ ε₁ ε₂ * ψ) • modeL ε₁ ε₂ χ N 0, yangianE ε₁ ε₂ χ N k⁆ =
      yangianE ε₁ ε₂ χ N (k + 1) + (-(sigma₃ ε₁ ε₂ * ψ)) • yangianE ε₁ ε₂ χ N k := fun k => by
    rw [sub_lie, smul_lie, lie_modeL_zero_yangianE, neg_smul, ← sub_eq_add_neg]
    rfl
  rw [Yangian.shiftSeq_succ]
  simp only [Yangian.shiftSeq, lie_sum, lie_smul, h, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

variable (hM : modeJ ε₁ ε₂ ψ M 0 = 0) (hN : modeJ ε₁ ε₂ χ N 0 = 0)
  (hL : ⨆ j : ℕ, Module.End.eigenspace (modeL ε₁ ε₂ χ N 0) (j : K) = ⊤)

include hL

/-- The mode `J_n` raises the energy by `-n`. -/
theorem modeJ_mem_raising (n : ℤ) : modeJ ε₁ ε₂ χ N n ∈ raising (energyGE (modeL ε₁ ε₂ χ N 0)) (-n) :=
  mem_raising_of_lie hL (by
    have h := (currentModes ε₁ ε₂ χ N).LJ 0 n
    rwa [zero_add, ← Int.cast_neg] at h)

/-- The operators `g_n = ∑ₖ C(n,k) c^{n-k} e_k` raise the energy by `1`. -/
theorem shiftE_mem_raising (c : K) (n : ℕ) :
    Yangian.shiftSeq c (yangianE ε₁ ε₂ χ N) n ∈ raising (energyGE (modeL ε₁ ε₂ χ N 0)) 1 :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mem_raising_of_lie hL (by
    rw [lie_modeL_zero_yangianE, Int.cast_one, one_smul]))

/-- The operator `t - c L₀` preserves the energy. -/
theorem shiftT_mem_raising (c : K) :
    yangianT ε₁ ε₂ χ N - c • modeL ε₁ ε₂ χ N 0 ∈ raising (energyGE (modeL ε₁ ε₂ χ N 0)) 0 := by
  have h : ⁅yangianT ε₁ ε₂ χ N, modeL ε₁ ε₂ χ N 0⁆ = 0 := (currentModes ε₁ ε₂ χ N).hamiltonian_lie_L_zero
  refine mem_raising_of_lie hL ?_
  rw [lie_sub, lie_smul, lie_self, smul_zero, sub_zero, ← lie_skew, h, neg_zero, Int.cast_zero, zero_smul]

include hM hN

/-- **The leading part of `t` on `M ⊗ N`**: up to an operator that raises the energy of the second factor by `2`, it is
`t ⊗ 1 + 1 ⊗ (t - σ₃ψ L₀) + σ₃ J₁ ⊗ J₋₁`. -/
theorem yangianT_sub_mem : yangianT ε₁ ε₂ (ψ + χ) (M ⊗[K] N) - (TensorProduct.map (yangianT ε₁ ε₂ ψ M) 1 +
      TensorProduct.map 1 (yangianT ε₁ ε₂ χ N - (sigma₃ ε₁ ε₂ * ψ) • modeL ε₁ ε₂ χ N 0) +
        TensorProduct.map (sigma₃ ε₁ ε₂ • modeJ ε₁ ε₂ ψ M 1) (modeJ ε₁ ε₂ χ N (-1))) ∈
    raising (tensorGE M (modeL ε₁ ε₂ χ N 0)) 2 := by
  refine mem_raising_tensorGE fun k x z hz => ?_
  obtain ⟨a, ha⟩ := smooth_modeJ ε₁ ε₂ ψ M x
  obtain ⟨b, hb⟩ := smooth_modeJ ε₁ ε₂ χ N z
  -- the difference is the sum of the terms `σ₃ m J_m x ⊗ J₋ₘ z` with `m ≥ 2`
  have h : yangianT ε₁ ε₂ (ψ + χ) (M ⊗[K] N) (x ⊗ₜ z) - (yangianT ε₁ ε₂ ψ M x ⊗ₜ[K] z +
      x ⊗ₜ[K] (yangianT ε₁ ε₂ χ N - (sigma₃ ε₁ ε₂ * ψ) • modeL ε₁ ε₂ χ N 0) z +
        (sigma₃ ε₁ ε₂ • modeJ ε₁ ε₂ ψ M 1 x) ⊗ₜ[K] modeJ ε₁ ε₂ χ N (-1) z) =
      sigma₃ ε₁ ε₂ • ∑ m ∈ range (max a b), (((m + 1 : ℕ) : K) + 1) •
        (modeJ ε₁ ε₂ ψ M (((m + 1 : ℕ) : ℤ) + 1) x ⊗ₜ[K] modeJ ε₁ ε₂ χ N (-(((m + 1 : ℕ) : ℤ) + 1)) z) := by
    rw [yangianT_tmul ε₁ ε₂ ψ χ x z (K := max a b + 1) (fun m hm => ha _ (by omega)) (fun m hm => hb _ (by omega)),
      hM, hN, Finset.sum_range_succ']
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, TensorProduct.tmul_sub,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_zero, TensorProduct.zero_tmul, smul_zero,
      Nat.cast_zero, zero_add, one_smul]
    module
  refine Set.mem_of_eq_of_mem h (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
    (tmul_mem_tensorGE _ ?_)))
  exact energyGE_antitone (by push_cast; omega) (mem_raising.mp (modeJ_mem_raising hL _) k z hz)

/-- **The leading part of `e_n` on `M ⊗ N`**: up to an operator that raises the energy of the second factor by `2`, it
is `e_n ⊗ 1 + 1 ⊗ g_n + ∑_{i < n} σ₃ψ_i ⊗ g_{n-1-i}` with `g_n = ∑ₖ C(n,k) (-σ₃ψ)^{n-k} e_k`. -/
theorem yangianE_sub_mem (n : ℕ) : yangianE ε₁ ε₂ (ψ + χ) (M ⊗[K] N) n - (TensorProduct.map (yangianE ε₁ ε₂ ψ M n) 1 +
      leading (fun i => sigma₃ ε₁ ε₂ • yangianPsi ε₁ ε₂ ψ M i)
        (Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianE ε₁ ε₂ χ N)) n) ∈
    raising (tensorGE M (modeL ε₁ ε₂ χ N 0)) 2 := by
  refine sub_leading_mem (T := yangianT ε₁ ε₂ (ψ + χ) (M ⊗[K] N)) (t := yangianT ε₁ ε₂ ψ M)
    (j := sigma₃ ε₁ ε₂ • modeJ ε₁ ε₂ ψ M 1) ?_ (shiftT_mem_raising hL (sigma₃ ε₁ ε₂ * ψ)) (fun _ => rfl) (fun n => ?_)
    (fun n => ?_) lie_shiftT_shiftE (shiftE_mem_raising hL _) ?_ (fun _ => rfl) n
  · rw [Yangian.shiftSeq_zero]
    exact yangianT_sub_mem hM hN hL
  · -- `[J₁, e_n] = [e_n, f₀] = ψ_n`
    have h : ⁅yangianE ε₁ ε₂ ψ M n, -modeJ ε₁ ε₂ ψ M 1⁆ = yangianPsi ε₁ ε₂ ψ M n := rfl
    rw [smul_lie, ← h, lie_neg, lie_skew]
  · rw [lie_smul, lie_yangianT_yangianPsi, smul_zero]
  · rw [Yangian.shiftSeq_zero]
    exact TensorProduct.ext' fun x z => modeJ_tmul ε₁ ε₂ ψ χ x z (-1)

/-- **The leading part of `ψ_n` on `M ⊗ N`**: up to an operator that raises the energy of the second factor by `1`, it
is `ψ_n ⊗ 1 + 1 ⊗ ψ̃_n + ∑_{i < n} σ₃ψ_i ⊗ ψ̃_{n-1-i}` with `ψ̃_n = ∑ₖ C(n,k) (-σ₃ψ)^{n-k} ψ_k`. So the leading part of
`ψ(u)` is `ψ_M(u) ⊗ ψ_N(u + σ₃ψ)`. -/
theorem yangianPsi_sub_mem (n : ℕ) :
    yangianPsi ε₁ ε₂ (ψ + χ) (M ⊗[K] N) n - (TensorProduct.map (yangianPsi ε₁ ε₂ ψ M n) 1 +
      leading (fun i => sigma₃ ε₁ ε₂ • yangianPsi ε₁ ε₂ ψ M i)
        (Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianPsi ε₁ ε₂ χ N)) n) ∈
    raising (tensorGE M (modeL ε₁ ε₂ χ N 0)) 1 := by
  have hF : yangianF ε₁ ε₂ (ψ + χ) (M ⊗[K] N) 0 = TensorProduct.map (yangianF ε₁ ε₂ ψ M 0) 1 +
      TensorProduct.map 1 (yangianF ε₁ ε₂ χ N 0) := TensorProduct.ext' fun x z => by
    change -modeJ ε₁ ε₂ (ψ + χ) (M ⊗[K] N) 1 (x ⊗ₜ z) = (-modeJ ε₁ ε₂ ψ M 1 x) ⊗ₜ z + x ⊗ₜ (-modeJ ε₁ ε₂ χ N 1 z)
    rw [modeJ_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_add]
  have h := lie_sub_leading_mem (f := yangianF ε₁ ε₂ ψ M 0) (fun _ => rfl) (f' := yangianF ε₁ ε₂ χ N 0)
    (q := Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianPsi ε₁ ε₂ χ N)) (fun n => ?_)
    (neg_mem (modeJ_mem_raising hL 1)) (shiftE_mem_raising hL _) (yangianE_sub_mem hM hN hL n)
  · rwa [← hF] at h
  · simp only [Yangian.shiftSeq, sum_lie, smul_lie]
    rfl

end Modes

/-! ### The leading part of a joint eigenvector -/

section LeadingVector

variable {K M N ι : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {L : Module.End K N} {S : Submodule K N} {m : ι → M} {σ : K}

/-- The operator `ξ_n + b_n + σ ∑_{k < n} ξ_k b_{n-1-k}`. If `b_n z = ζ_n z` for all `n`, it maps `z` to
`(Yangian.mulSeq σ ξ ζ)_n z`. -/
def mulSeqOp (σ : K) (ξ : ℕ → K) (b : ℕ → Module.End K N) (n : ℕ) : Module.End K N :=
  ξ n • 1 + b n + σ • ∑ k ∈ range n, ξ k • b (n - 1 - k)

/-- If `p_n x = ξ_n x` for all `n`, then `p_n ⊗ 1 + 1 ⊗ b_n + ∑_{i < n} σp_i ⊗ b_{n-1-i}` maps `x ⊗ z` to
`x ⊗ (ξ_n + b_n + σ ∑_{k < n} ξ_k b_{n-1-k}) z`. -/
theorem leading_tmul {p : ℕ → Module.End K M} {x : M} {ξ : ℕ → K} (hx : ∀ n, p n x = ξ n • x)
    (b : ℕ → Module.End K N) (n : ℕ) (z : N) :
    (map (p n) 1 + leading (fun i => σ • p i) b n : Module.End K (M ⊗[K] N)) (x ⊗ₜ z) = x ⊗ₜ mulSeqOp σ ξ b n z := by
  simp only [leading, mulSeqOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    TensorProduct.map_tmul, one_apply_eq_self, hx, ← TensorProduct.smul_tmul', TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.tmul_sum, Finset.smul_sum, add_assoc]

variable [CharZero K] (hL : ⨆ j : ℕ, L.eigenspace (j : K) = ⊤) (hS : ∀ z ∈ S, L z ∈ S)

include hL hS

/-- A subspace that is stable under `L` is spanned by the eigenvectors of `L` that it contains. -/
theorem le_iSup_inf_eigenspace : S ≤ ⨆ j : ℕ, S ⊓ L.eigenspace (j : K) := by
  classical
  intro z hz
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ z).mp
    (hL ▸ Submodule.mem_top : z ∈ ⨆ j : ℕ, L.eigenspace (j : K))
  refine Submodule.sum_mem _ fun j hj => Submodule.mem_iSup_of_mem j ⟨?_, hf j⟩
  have h : ∑ i ∈ f.support.erase j, f i ∈ ⨆ i : {i : ℕ // i ≠ j}, L.eigenspace ((i : ℕ) : K) :=
    Submodule.sum_mem _ fun i hi =>
      Submodule.mem_iSup_of_mem (⟨i, Finset.ne_of_mem_erase hi⟩ : {i : ℕ // i ≠ j}) (hf i)
  refine W1Inf.IrreducibleModule.mem_of_add_mem (fun i => Nat.cast_injective.ne i.2) hS
    (Module.End.mem_eigenspace_iff.mp (hf j)) h ?_
  rwa [Finset.add_sum_erase _ _ hj]

/-- Let `S` be stable under `L`. Every `y ≠ 0` in the span of the `m_i ⊗ z`, `z ∈ S`, is a finite sum `∑ m_i ⊗ z_{ij}`
with `z_{ij} ∈ S` and `L z_{ij} = j z_{ij}`, and one of the terms with the smallest `j` that occurs has `z_{ij} ≠ 0`. -/
theorem exists_decomposition {y : M ⊗[K] N} (hy0 : y ≠ 0)
    (hy : y ∈ Submodule.span K {w | ∃ i, ∃ z ∈ S, w = m i ⊗ₜ[K] z}) :
    ∃ (s : Finset (ι × ℕ)) (z : ι × ℕ → N) (p₀ : ι × ℕ), y = ∑ p ∈ s, m p.1 ⊗ₜ[K] z p ∧
      (∀ p, z p ∈ S ∧ L (z p) = (p.2 : K) • z p) ∧ p₀ ∈ s ∧ z p₀ ≠ 0 ∧ ∀ p ∈ s, p₀.2 ≤ p.2 := by
  let P : ι × ℕ → Submodule K (M ⊗[K] N) := fun p =>
    (S ⊓ L.eigenspace (p.2 : K)).map (TensorProduct.mk K M N (m p.1))
  have h : y ∈ ⨆ p, P p := by
    refine Submodule.span_le.mpr ?_ hy
    rintro _ ⟨i, z, hz, rfl⟩
    have h1 : ⨆ j : ℕ, S ⊓ L.eigenspace (j : K) ≤ (⨆ p, P p).comap (TensorProduct.mk K M N (m i)) :=
      iSup_le fun j z hz => Submodule.mem_iSup_of_mem (i, j) ⟨z, hz, rfl⟩
    exact h1 (le_iSup_inf_eigenspace hL hS hz)
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ y).mp h
  choose z hz hzf using hf
  have hne : f.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 => hy0 (by
    rw [Finsupp.sum, h0, Finset.sum_empty])
  obtain ⟨p₀, hp₀, hmin⟩ := f.support.exists_min_image Prod.snd hne
  refine ⟨f.support, z, p₀, Finset.sum_congr rfl fun p _ => (hzf p).symm,
    fun p => ⟨(hz p).1, Module.End.mem_eigenspace_iff.mp (hz p).2⟩, hp₀, fun h0 => ?_, hmin⟩
  exact Finsupp.mem_support_iff.mp hp₀ (by rw [← hzf, h0, map_zero])

/-- **The leading part of a joint eigenvector.** Let the operators `P_n` on `M ⊗ N` have the leading part
`p_n ⊗ 1 + 1 ⊗ q_n + σ ∑_{i < n} p_i ⊗ q_{n-1-i}`, up to operators that raise the energy by `1`, where the `q_n` commute
with `L`. Let the `m_i` be linearly independent joint eigenvectors of the `p_n` with the eigenvalues `ξ_i`, and let
`S ⊆ N` be stable under `L`. If a combination `y ≠ 0` of the `m_i ⊗ z`, `z ∈ S`, satisfies `P_n y = η_n y` for all `n`,
then there are `i` and `z ≠ 0` in `S` with `(ξ_{i,n} + q_n + σ ∑_{k < n} ξ_{i,k} q_{n-1-k}) z = η_n z` for all `n`. -/
theorem exists_leading_eigenvector {p : ℕ → Module.End K M} {q : ℕ → Module.End K N}
    {P : ℕ → Module.End K (M ⊗[K] N)}
    (hP : ∀ n, P n - (map (p n) 1 + leading (fun i => σ • p i) q n) ∈ raising (tensorGE M L) 1)
    (hq : ∀ n, ⁅L, q n⁆ = 0) (hm : LinearIndependent K m) {ξ : ι → ℕ → K} (hξ : ∀ i n, p n (m i) = ξ i n • m i)
    {y : M ⊗[K] N} (hy0 : y ≠ 0) (hy : y ∈ Submodule.span K {w | ∃ i, ∃ z ∈ S, w = m i ⊗ₜ[K] z}) {η : ℕ → K}
    (hη : ∀ n, P n y = η n • y) : ∃ i, ∃ z ∈ S, z ≠ 0 ∧ ∀ n, mulSeqOp σ (ξ i) q n z = η n • z := by
  classical
  obtain ⟨s, z, p₀, hys, hz, hp₀, hz0, hmin⟩ := exists_decomposition hL hS hy0 hy
  refine ⟨p₀.1, z p₀, (hz p₀).1, hz0, fun n => ?_⟩
  let D : ι → Module.End K N := fun i => mulSeqOp σ (ξ i) q n - η n • 1
  have hD : ∀ p : ι × ℕ, L (D p.1 (z p)) = (p.2 : K) • D p.1 (z p) := fun p => by
    have h : L * D p.1 = D p.1 * L := sub_eq_zero.mp (show ⁅L, D p.1⁆ = 0 by
      simp only [D, mulSeqOp, lie_sub, lie_add, lie_smul, lie_sum, lie_one, hq, smul_zero, Finset.sum_const_zero,
        add_zero, sub_zero])
    rw [← mul_apply_eq_comp, h, mul_apply_eq_comp, (hz p).2, map_smul]
  -- the leading part of `P_n - η_n` maps `y` to a vector of energy `> p₀.2`
  have h1 : ∑ p ∈ s, m p.1 ⊗ₜ[K] D p.1 (z p) ∈ tensorGE M L (p₀.2 + 1) := by
    have h2 : y ∈ tensorGE M L p₀.2 := hys ▸ Submodule.sum_mem _ fun p hp =>
      tmul_mem_tensorGE _ (mem_energyGE (by exact_mod_cast hmin p hp) (hz p).2)
    have h3 : ∑ p ∈ s, m p.1 ⊗ₜ[K] D p.1 (z p) =
        -(P n - (map (p n) 1 + leading (fun i => σ • p i) q n) : Module.End K (M ⊗[K] N)) y := by
      rw [LinearMap.sub_apply, hη, neg_sub, hys, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [leading_tmul (hξ i.1), LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        TensorProduct.tmul_sub, TensorProduct.tmul_smul]
    rw [h3]
    exact neg_mem (mem_raising.mp (hP n) _ _ h2)
  -- compare the coefficients of `m_i`, `i = p₀.1`
  obtain ⟨φ, hφ⟩ := exists_dual hm p₀.1
  let c : M ⊗[K] N →ₗ[K] N := (TensorProduct.lid K N).toLinearMap ∘ₗ map φ LinearMap.id
  have hc : ∀ x u, c (x ⊗ₜ u) = φ x • u := fun x u => by simp [c]
  have h2 : tensorGE M L (p₀.2 + 1) ≤ (energyGE L (p₀.2 + 1)).comap c := Submodule.map₂_le.mpr fun x _ u hu => by
    change c (x ⊗ₜ u) ∈ energyGE L _
    rw [hc]
    exact Submodule.smul_mem _ _ hu
  have h3 := h2 h1
  rw [Submodule.mem_comap, map_sum, ← Finset.add_sum_erase _ _ hp₀, hc, hφ, ite_eq_left rfl, one_smul] at h3
  have h4 : D p₀.1 (z p₀) ∈ energyGE L (p₀.2 + 1) := (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun p hp => by
    rw [hc, hφ]
    split_ifs with h
    · have h5 := hmin p (Finset.mem_of_mem_erase hp)
      have h6 : p.2 ≠ p₀.2 := fun h6 => Finset.ne_of_mem_erase hp (Prod.ext h h6)
      rw [one_smul]
      exact mem_energyGE (by omega) (hD p)
    · rw [zero_smul]; exact zero_mem _)).mp h3
  exact sub_eq_zero.mp (W1Inf.IrreducibleModule.eq_zero_of_mem_iSup
    (μ := fun i : {j : ℕ // (p₀.2 : ℤ) + 1 ≤ j} => ((i : ℕ) : K)) (h := (p₀.2 : K))
    (fun i => Nat.cast_injective.ne (by have := i.2; omega)) (hD p₀) h4)

end LeadingVector

/-- Let `b_n = ∑ₖ C(n,k) c^{n-k} ψ_k`, and let `(ξ_n + b_n + σ ∑_{k < n} ξ_k b_{n-1-k}) z = η_n z` for all `n`, where
`z ≠ 0`. Then `z` is a joint eigenvector of the `ψ_n`. If `ζ` are its eigenvalues, then `η(u) = ξ(u) ζ(u - c)`. -/
theorem exists_eigenvalues {K N : Type*} [Field K] [AddCommGroup N] [Module K N] {Ψ : ℕ → Module.End K N} {z : N}
    (hz : z ≠ 0) {σ c : K} {ξ η : ℕ → K} (h : ∀ n, mulSeqOp σ ξ (Yangian.shiftSeq c Ψ) n z = η n • z) :
    ∃ ζ : ℕ → K, (∀ n, Ψ n z = ζ n • z) ∧ η = Yangian.mulSeq σ ξ (Yangian.shiftSeq c ζ) := by
  have hzz := Submodule.mem_span_singleton_self (R := K) z
  have h0 : ∀ n, ξ n • z + Yangian.shiftSeq c Ψ n z + σ • ∑ k ∈ range n, ξ k • Yangian.shiftSeq c Ψ (n - 1 - k) z =
      η n • z := fun n => by
    simpa only [mulSeqOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, one_apply_eq_self] using h n
  have h1 : ∀ n, Yangian.shiftSeq c Ψ n z = ∑ k ∈ range (n + 1), ((n.choose k : K) * c ^ (n - k)) • Ψ k z := fun n => by
    rw [Yangian.shiftSeq, LinearMap.sum_apply]; rfl
  -- the operators `b_n` act on `z` by numbers
  have h2 : ∀ n, Yangian.shiftSeq c Ψ n z ∈ Submodule.span K {z} := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have e : Yangian.shiftSeq c Ψ n z = η n • z - ξ n • z -
          σ • ∑ k ∈ range n, ξ k • Yangian.shiftSeq c Ψ (n - 1 - k) z := by rw [← h0]; abel
      rw [e]
      exact sub_mem (sub_mem (Submodule.smul_mem _ _ hzz) (Submodule.smul_mem _ _ hzz)) (Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (ih _ (by have := Finset.mem_range.mp hk; omega))))
  -- so do the operators `ψ_n`
  have h3 : ∀ n, Ψ n z ∈ Submodule.span K {z} := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have e : Ψ n z = Yangian.shiftSeq c Ψ n z - ∑ k ∈ range n, ((n.choose k : K) * c ^ (n - k)) • Ψ k z := by
        rw [h1, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, one_smul,
          add_sub_cancel_left]
      rw [e]
      exact sub_mem (h2 n) (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (ih k (Finset.mem_range.mp hk)))
  choose ζ hζ using fun n => Submodule.mem_span_singleton.mp (h3 n)
  have h4 : ∀ n, Yangian.shiftSeq c Ψ n z = Yangian.shiftSeq c ζ n • z := fun n => by
    rw [h1, Yangian.shiftSeq, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [← hζ, smul_smul, smul_eq_mul]
  refine ⟨ζ, fun n => (hζ n).symm, funext fun n => smul_left_injective K hz ?_⟩
  change η n • z = _ • z
  rw [← h0, Yangian.mulSeq, add_smul, add_smul, h4, mul_smul, Finset.sum_smul]
  simp only [h4, smul_smul]

end TensorSpectrum

namespace W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K} {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [VertexModule K (W1Inf K ε₁ ε₂ χ) N]

open TensorSpectrum in
/-- **Joint eigenvectors of the `ψ_n` in a tensor product `M ⊗ N`.** The operator `t` of the tensor product is the sum
of `t ⊗ 1 + 1 ⊗ (t - σ₃ψL₀)` and of terms `J_m ⊗ J₋ₘ` that raise the energy of the second factor. So on the part of
lowest energy in the second factor `ψ(u)` acts by `ψ_M(u) ⊗ ψ_N(u + σ₃ψ)`.

Let `m_i` be linearly independent joint eigenvectors in `M` with the eigenvalues `ξ_i`, and let `S ⊆ N` be a subspace
that is stable under `L₀`. Suppose that `J₀ = 0` on `M` and `N`, and that `N` is the sum of the eigenspaces of `L₀` with
the eigenvalues `0, 1, 2, …`. If a combination `y ≠ 0` of the vectors `m_i ⊗ z`, `z ∈ S`, is a joint eigenvector, then
there are an index `i` and a joint eigenvector `z ≠ 0` in `S` with the eigenvalues `ζ` such that `y` has the eigenvalues
of `ξ_i(u) ζ(u + σ₃ψ)`. -/
theorem exists_joint_eigenvector_of_tensor (hM : modeJ ε₁ ε₂ ψ M 0 = 0) (hN : modeJ ε₁ ε₂ χ N 0 = 0)
    (hL : ⨆ j : ℕ, Module.End.eigenspace (modeL ε₁ ε₂ χ N 0) (j : K) = ⊤) {ι : Type*} {m : ι → M}
    (hm : LinearIndependent K m) {ξ : ι → ℕ → K} (hξ : ∀ i n, yangianPsi ε₁ ε₂ ψ M n (m i) = ξ i n • m i)
    {S : Submodule K N} (hS : ∀ z ∈ S, modeL ε₁ ε₂ χ N 0 z ∈ S) {y : M ⊗[K] N} (hy0 : y ≠ 0)
    (hy : y ∈ Submodule.span K {w | ∃ i, ∃ z ∈ S, w = m i ⊗ₜ[K] z}) {η : ℕ → K}
    (hη : letI := tensorModule ε₁ ε₂ ψ χ M N; ∀ n, yangianPsi ε₁ ε₂ (ψ + χ) (M ⊗[K] N) n y = η n • y) :
    ∃ i, ∃ z ∈ S, z ≠ 0 ∧ ∃ ζ : ℕ → K, (∀ n, yangianPsi ε₁ ε₂ χ N n z = ζ n • z) ∧
      η = Yangian.mulSeq (sigma₃ ε₁ ε₂) (ξ i) (Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) ζ) := by
  have _ : CharZero K := algebraRat.charZero K
  have hq : ∀ n, ⁅modeL ε₁ ε₂ χ N 0, Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianPsi ε₁ ε₂ χ N) n⁆ = 0 := fun n => by
    simp only [Yangian.shiftSeq, lie_sum, lie_smul, lie_modeL_zero_yangianPsi, smul_zero, Finset.sum_const_zero]
  obtain ⟨i, z, hzS, hz0, hz⟩ :=
    exists_leading_eigenvector hL hS (yangianPsi_sub_mem hM hN hL) hq hm hξ hy0 hy hη
  exact ⟨i, z, hzS, hz0, exists_eigenvalues hz0 hz⟩

end W1Inf

end W1Infinity
