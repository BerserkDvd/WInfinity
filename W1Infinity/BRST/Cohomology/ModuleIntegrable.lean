module

public import W1Infinity.BRST.Cohomology.Irrational
public import W1Infinity.BRST.Cohomology.SuperModule
public import W1Infinity.VertexAlgebra.Basic

/-!
# Integrable modules over a vertex superalgebra with currents of `𝔤𝔩(M|L)`

Let `A` be a vertex superalgebra with currents `X` of `𝔤𝔩(M|L)`, and let `S` be a module over `A` on the space `N`. The
action of the currents on `N` is integrable for an operator `L` (`ModuleIntegrable`) if `N` is the union of an
increasing sequence of finite dimensional subspaces `F w` that are stable under the zero modes of the currents and
under `L`, the positive modes map `F (w + 1)` to `F w` and annihilate `F 0`, and the zero modes of the currents `E_ii`
are diagonalizable with integral eigenvalues. This is the module version of `Integrable`.

* `ModuleIntegrable.ofBigrading`: **a bigrading gives an integrable action for the Sugawara operator.** Let `N` be the
  sum of finite dimensional subspaces `P d c`, `d, c ∈ ℤ` (the energy and the charge), let the energy be bounded below
  in every charge sector, `P d c = 0` for `d < low c`, let the mode `X₍ₙ₎` of a current map `P d c` to `P (d - n) c`,
  and let the zero modes of the `E_ii` be diagonalizable with integral eigenvalues. The sum need not be direct.
* `ModuleIntegrable.ofOperators`: the same for the joint eigenspaces of two operators `D` and `C` with
  `[D, X₍ₙ₎] = -n X₍ₙ₎` and `[C, X₍ₙ₎] = 0`.

*Proof.* `F w` is the sum of the pieces `P d c` with `|c| ≤ w` and `low c ≤ d ≤ low c + w - |c|`. These are finitely
many pieces. A positive mode `X₍ₙ₊₁₎` lowers `d` by `n + 1`, so it maps the pieces of `F (w + 1)` into pieces of `F w`
or into pieces below the bound, which are zero. The Sugawara operator `L = Ω₍₁₎`, `Ω = ∑ Y_ac X_a₍₋₁₎X_c`, preserves
every piece: by the iterate formula `(X_a₍₋₁₎X_c)₍₁₎` is a sum of products `X_a₍₋₁₋ⱼ₎X_c₍₁₊ⱼ₎` and `X_c₍₋ⱼ₎X_a₍ⱼ₎`, and
each product preserves the energy.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology.GlSuper

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {p : ι → Parity}
  {A : Type*} [AddCommGroup A] [Module 𝕜 A] [VertexSuperAlgebra 𝕜 A] {κ : Form (gl 𝕜 p)} (X : Currents κ A)
  {N : Type*} [AddCommGroup N] [Module 𝕜 N] (S : VertexSuperModule 𝕜 A N)

/-- The vectors of `N` of the weight `l`: for every index `i` the zero mode of the current `E_ii` acts by the integer
`l i`. -/
def moduleWtSpace (l : ι → ℤ) : Submodule 𝕜 N :=
  ⨅ i, LinearMap.ker (S.act 0 (X.X (i, i)) - ((l i : ℤ) : 𝕜) • LinearMap.id)

/-- **Integrable modules**, with respect to an operator `L`, in the application the Sugawara operator. The module is the
union of an increasing sequence of finite dimensional subspaces `F w` that are stable under the zero modes of the
currents and under `L`, the positive modes map `F (w + 1)` to `F w` and annihilate `F 0`, and the weights are integral.
-/
structure ModuleIntegrable (L : Module.End 𝕜 N) where
  /-- The increasing sequence of subspaces. -/
  F : ℕ → Submodule 𝕜 N
  /-- The sequence is increasing. -/
  mono : Monotone F
  /-- The subspaces are finite dimensional. -/
  fin : ∀ w, FiniteDimensional 𝕜 (F w)
  /-- The union of the subspaces is the whole module. -/
  exh : ⨆ w, F w = ⊤
  /-- The zero modes of the currents preserve the subspaces. -/
  zero : ∀ a w, ∀ x ∈ F w, S.act 0 (X.X a) x ∈ F w
  /-- The positive modes annihilate the first subspace. -/
  pos_zero : ∀ a (n : ℕ), ∀ x ∈ F 0, S.act ((n : ℤ) + 1) (X.X a) x = 0
  /-- The positive modes map every other subspace to the preceding one. -/
  pos : ∀ a (n w : ℕ), ∀ x ∈ F (w + 1), S.act ((n : ℤ) + 1) (X.X a) x ∈ F w
  /-- The operator `L` preserves the subspaces. -/
  L_mem : ∀ w, ∀ x ∈ F w, L x ∈ F w
  /-- The zero modes of the currents `E_ii` are diagonalizable with integral eigenvalues. -/
  wt : ⨆ l, moduleWtSpace X S l = ⊤

/-! ### Bigradings -/

section Bigrading

variable {X S} (P : ℤ → ℤ → Submodule 𝕜 N) (low : ℤ → ℤ)

/-- The sum of the pieces `P d c` with `|c| ≤ w` and `low c ≤ d ≤ low c + w - |c|`. -/
def bigradingF (w : ℕ) : Submodule 𝕜 N :=
  ⨆ c : Finset.Icc (-(w : ℤ)) w, ⨆ d : Finset.Icc (low c) (low c + w - |(c : ℤ)|), P d c

variable {P low}

omit [Algebra ℚ 𝕜] in
/-- The pieces in the range belong to the sum. -/
theorem le_bigradingF {w : ℕ} {d c : ℤ} (h1 : low c ≤ d) (h2 : d - low c + |c| ≤ w) : P d c ≤ bigradingF P low w := by
  have hc : c ∈ Finset.Icc (-(w : ℤ)) w := Finset.mem_Icc.mpr ⟨by
    have := abs_nonneg (d - low c); have := neg_abs_le c; linarith, by have := le_abs_self c; linarith⟩
  have hd : d ∈ Finset.Icc (low c) (low c + w - |c|) := Finset.mem_Icc.mpr ⟨h1, by linarith⟩
  exact le_iSup_of_le (⟨c, hc⟩ : Finset.Icc (-(w : ℤ)) w)
    (le_iSup_of_le (⟨d, hd⟩ : Finset.Icc (low c) (low c + w - |c|)) le_rfl)

omit [Algebra ℚ 𝕜] in
/-- A subspace that contains the pieces in the range contains the sum. -/
theorem bigradingF_le {w : ℕ} {Q : Submodule 𝕜 N}
    (h : ∀ d c, low c ≤ d → d - low c + |c| ≤ w → P d c ≤ Q) : bigradingF P low w ≤ Q := by
  refine iSup_le fun c => iSup_le fun d => h d c (Finset.mem_Icc.mp d.2).1 ?_
  have := (Finset.mem_Icc.mp d.2).2
  linarith

variable (hact : ∀ a (n : ℤ) d c, ∀ x ∈ P d c, S.act n (X.X a) x ∈ P (d - n) c)
include hact

/-- A mode of a current shifts the energy, with an arbitrary name for the shifted energy. -/
theorem act_mem_of_eq {a : ι × ι} {n d d' c : ℤ} (h : d' = d - n) {x : N} (hx : x ∈ P d c) :
    S.act n (X.X a) x ∈ P d' c := h ▸ hact a n d c x hx

variable {κ' : Form (gl 𝕜 p)} (Y : Inverse κ')

/-- **The Sugawara operator preserves the pieces**, because the products `X_a₍₋₁₋ⱼ₎X_c₍₁₊ⱼ₎` and `X_c₍₋ⱼ₎X_a₍ⱼ₎` of
the iterate formula preserve the energy. -/
theorem sugawara_mem (d c : ℤ) {x : N} (hx : x ∈ P d c) : S.act 1 (X.Ω Y) x ∈ P d c := by
  rw [Currents.Ω, map_sum, LinearMap.sum_apply]
  refine sum_mem fun a _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine sum_mem fun b _ => ?_
  rw [map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  rw [S.iterate_formula (X.par a) (X.par b)]
  refine finiteSum_mem _ fun j => Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
  · exact act_mem_of_eq hact (by ring) (hact b _ d c x hx)
  · exact act_mem_of_eq hact (by ring) (hact a _ d c x hx)

variable (hP : ⨆ d, ⨆ c, P d c = ⊤) (hfin : ∀ d c, FiniteDimensional 𝕜 (P d c))
  (hlow : ∀ d c, d < low c → P d c = ⊥) (hwt : ⨆ l, moduleWtSpace X S l = ⊤)

/-- **A bigrading gives an integrable action for the Sugawara operator.** Let the module be the sum of finite
dimensional subspaces `P d c`, let `P d c = 0` for `d < low c`, let the modes `X₍ₙ₎` of the currents map `P d c` to
`P (d - n) c`, and let the zero modes of the currents `E_ii` be diagonalizable with integral eigenvalues. -/
def ModuleIntegrable.ofBigrading : ModuleIntegrable X S (S.act 1 (X.Ω Y)) where
  F := bigradingF P low
  mono w w' h := bigradingF_le fun d c h1 h2 => le_bigradingF h1 (h2.trans (by exact_mod_cast h))
  fin w := by
    have : ∀ (c : Finset.Icc (-(w : ℤ)) w) (d : Finset.Icc (low c) (low c + w - |(c : ℤ)|)),
        FiniteDimensional 𝕜 (P d c) := fun c d => hfin d c
    have : ∀ c : Finset.Icc (-(w : ℤ)) w,
        FiniteDimensional 𝕜 ↥(⨆ d : Finset.Icc (low c) (low c + w - |(c : ℤ)|), P d c) :=
      fun c => Submodule.finiteDimensional_iSup _
    exact Submodule.finiteDimensional_iSup _
  exh := by
    refine eq_top_iff.mpr (hP ▸ iSup_le fun d => iSup_le fun c => ?_)
    rcases lt_or_ge d (low c) with h | h
    · rw [hlow d c h]
      exact bot_le
    · refine le_trans (le_bigradingF h (w := (d - low c + |c|).toNat) (Int.self_le_toNat _)) (le_iSup _ _)
  zero a w x hx := by
    refine bigradingF_le (Q := (bigradingF P low w).comap (S.act 0 (X.X a))) (fun d c h1 h2 y hy => ?_) hx
    exact le_bigradingF h1 h2 (act_mem_of_eq hact (sub_zero d).symm hy)
  pos_zero a n x hx := by
    refine bigradingF_le (Q := LinearMap.ker (S.act ((n : ℤ) + 1) (X.X a))) (fun d c h1 h2 y hy => ?_) hx
    have h3 := hact a ((n : ℤ) + 1) d c y hy
    rw [hlow _ c (by have := abs_nonneg c; push_cast at h2; omega)] at h3
    exact h3
  pos a n w x hx := by
    refine bigradingF_le (Q := (bigradingF P low w).comap (S.act ((n : ℤ) + 1) (X.X a)))
      (fun d c h1 h2 y hy => ?_) hx
    have h3 := hact a ((n : ℤ) + 1) d c y hy
    rcases lt_or_ge (d - ((n : ℤ) + 1)) (low c) with h | h
    · rw [hlow _ c h] at h3
      rw [Submodule.mem_comap, (Submodule.mem_bot 𝕜).mp h3]
      exact zero_mem _
    · exact le_bigradingF h (by push_cast at h2 ⊢; omega) h3
  L_mem w x hx := by
    refine bigradingF_le (Q := (bigradingF P low w).comap (S.act 1 (X.Ω Y))) (fun d c h1 h2 y hy => ?_) hx
    exact le_bigradingF h1 h2 (sugawara_mem hact Y d c hy)
  wt := hwt

end Bigrading

/-! ### Two operators -/

section Operators

variable {X S} {κ' : Form (gl 𝕜 p)} (Y : Inverse κ') (D C : Module.End 𝕜 N)

/-- The joint eigenspace of two operators for the integers `d` and `c`. -/
abbrev jointEigen (d c : ℤ) : Submodule 𝕜 N := Module.End.eigenspace D (d : 𝕜) ⊓ Module.End.eigenspace C (c : 𝕜)

variable (htop : ⨆ d : ℤ, ⨆ c : ℤ, jointEigen D C d c = ⊤) (hfin : ∀ d c : ℤ, FiniteDimensional 𝕜 (jointEigen D C d c))
  (low : ℤ → ℤ) (hlow : ∀ d c : ℤ, d < low c → jointEigen D C d c = ⊥)
  (hD : ∀ a (n : ℤ) x, D (S.act n (X.X a) x) = S.act n (X.X a) (D x) - (n : 𝕜) • S.act n (X.X a) x)
  (hC : ∀ a (n : ℤ) x, C (S.act n (X.X a) x) = S.act n (X.X a) (C x)) (hwt : ⨆ l, moduleWtSpace X S l = ⊤)

include hD hC in
/-- The mode `X₍ₙ₎` maps the joint eigenspace for `(d, c)` to the joint eigenspace for `(d - n, c)`. -/
theorem act_mem_jointEigen (a : ι × ι) (n d c : ℤ) (x : N) (hx : x ∈ jointEigen D C d c) :
    S.act n (X.X a) x ∈ jointEigen D C (d - n) c := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
  rw [Module.End.mem_eigenspace_iff] at h1 h2
  refine Submodule.mem_inf.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, Module.End.mem_eigenspace_iff.mpr ?_⟩
  · rw [hD, h1, map_smul, ← sub_smul]
    push_cast
    rfl
  · rw [hC, h2, map_smul]

/-- **Two operators with integral joint eigenvalues give an integrable action for the Sugawara operator.** The joint
eigenspaces of `D` and `C` span the module and are finite dimensional, `D` is bounded below by `low c` on the
eigenspace of `C` for `c`, `[D, X₍ₙ₎] = -n X₍ₙ₎`, `[C, X₍ₙ₎] = 0`, and the zero modes of the currents `E_ii` are
diagonalizable with integral eigenvalues. -/
def ModuleIntegrable.ofOperators : ModuleIntegrable X S (S.act 1 (X.Ω Y)) :=
  ModuleIntegrable.ofBigrading (act_mem_jointEigen D C hD hC) Y htop hfin hlow hwt

end Operators

end W1Infinity.BRST.Cohomology.GlSuper
