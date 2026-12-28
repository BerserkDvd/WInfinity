module

public import W1Infinity.Boxes.BoxModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The amplitudes of a system of states: the crystal identity and its consequences

For a system of states `x_Λ` of a box model (`Yangian.BoxModel.IsStates`), with
`e_j x_Λ = ∑_{s ∈ A(Λ)} sʲ a(Λ, s) x_{Λ+s}` and `f_j x_Λ = ∑_{s ∈ R(Λ)} sʲ b(Λ, s) x_{Λ-s}`, the field
`IsStates.mul_eq` is **the crystal identity** `a(Λ, s) b(Λ + s, s) = -r_Λ(s)`, where `σ₃ r_Λ(s)` is the residue of
the eigenvalue `ψ_Λ(u)` of `ψ(u)` at `u = s`; see Procházka, arXiv:1512.07178, (4.45), and Gaiotto–Rapčák,
arXiv:2012.04118, (4.21). The file also proves Procházka's identities (4.43), (4.44) and (4.46)–(4.48).
Here `P₋(z) = (z - ε₁)(z - ε₂)(z - ε₃)` and `P₊(z) = (z + ε₁)(z + ε₂)(z + ε₃)`. The theorems `boxPsi_cons_rec`,
`ef_diamond` and `exists_linearEquiv` assume `σ₃ ≠ 0`, and the last two also a base field of characteristic zero.

## Main statements

* `BoxModel.IsStates.mul_eq_rem`: `b(Λ, s) a(Λ - s, s) = r_Λ(s)` for `s ∈ R(Λ)`.
* `BoxModel.IsStates.boxPsi_eq_sum`: the eigenvalue of `ψ_n` on `x_Λ` is
  `∑_{s ∈ R(Λ)} b(Λ,s) a(Λ-s,s) sⁿ - ∑_{s ∈ A(Λ)} a(Λ,s) b(Λ+s,s) sⁿ`.
* `BoxModel.boxPsi_cons_rec`: how the eigenvalues change when a box is added. Those of `ψ₀` and `ψ₁` do not change, that
  of `ψ₂` grows by two, and the higher ones satisfy a recursion.
* `BoxModel.IsStates.ee_diamond`: `a(Λ,s) a(Λ+s,t) P₋(t - s) = a(Λ,t) a(Λ+t,s) P₊(t - s)` for `s ≠ t` in `A(Λ)`.
* `BoxModel.IsStates.ff_diamond`: `b(Λ,s) b(Λ-s,t) P₊(t - s) = b(Λ,t) b(Λ-t,s) P₋(t - s)` for `s ≠ t` in `R(Λ)`.
* `BoxModel.IsStates.ef_diamond`: `b(Λ,s) a(Λ-s,t) = a(Λ,t) b(Λ+t,s)` for `s ∈ R(Λ)` and `t ≠ s` in `A(Λ - s)`.
* `BoxModel.IsStates.exists_scale`, `BoxModel.IsStates.exists_linearEquiv`: two systems of states of the same box model
  differ by a diagonal change of basis `x_Λ ↦ μ_Λ x'_Λ`, which intertwines the `e_j`, `f_j`, `ψ_j`.
* `eq_zero_of_sum_mul_pow` (Vandermonde): if `∑_{i ∈ S} cᵢ xᵢᵏ = 0` for all `k` and the `xᵢ` are different, then
  all `cᵢ` vanish.

## Proofs

`mul_eq_rem` is the crystal identity for `Λ - s` together with `r_{Λ}(s) = -r_{Λ-s}(s)` (the field `res_cons`), and
`boxPsi_eq_sum` is the expansion `ψ_n(Λ) = ∑_s r_Λ(s) sⁿ` of the box model (the field `boxPsi_eq`) with both identities
inserted. The recursion of the eigenvalues is the expansion of `φ(u - h)` (`boxPsi_cons`, `boxPsi_singleton`).

The diamonds come from the relations of the affine Yangian. For `ee_diamond`, the quadratic relation between the `e_j`
applied to `x_Λ` gives an identity of vectors of the form `c · x_{Λ+s+t} = 0` (`BoxModel.exchange`); since
`x_{Λ+s+t} ≠ 0`, the coefficient `c` vanishes, and `c = 0` is the stated identity. The relation between the `f_j` is
the one between the `e_j` for the parameters `-ε₁`, `-ε₂`, which gives `ff_diamond`. For `ef_diamond`, the relation
`[e_j, f_i] = ψ_{i+j}` gives a formula for `f_i E(p) x_Λ` for every polynomial `p` (`E(p) = ∑ⱼ pⱼ e_j`); with the
Lagrange polynomial of `t` it computes `f₀ x_{Λ+t}`, and the coefficient of `x_{Λ+t-s}` is compared, using that the
`x_{Λ+t-s'}` are linearly independent (they have different eigenvalues of the `ψ_n`).

For `exists_scale` the numbers `μ_Λ` are defined by recursion along one chosen box that can be removed from each `Λ`,
`μ_Λ = μ_{Λ-c} a'(Λ-c, c)/a(Λ-c, c)`. That every other removable box gives the same recursion is proved by induction
on the number of boxes, with `ee_diamond` for both systems (the factor `P₊` does not vanish by the field `rem_sep`). In
`exists_linearEquiv` the map `x_Λ ↦ μ_Λ x'_Λ` intertwines the `e_j` by the definition of `μ`, the `f_j` by the crystal
identity (both systems have the same residues), and the `ψ_j` because both systems have the same eigenvalues.
`eq_zero_of_sum_mul_pow` evaluates the hypothesis on the polynomial `∏_{j ≠ i} (z - xⱼ)`, which vanishes at all the
points `xⱼ` except `xᵢ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BoxModel

open scoped Classical

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {ε₁ ε₂ : K} {χ : ℕ → K}
  {B : BoxModel ε₁ ε₂ χ} {E F Ψ : ℕ → Module.End K M} {x : Multiset K → M} {a b : Multiset K → K → K}
  {Λ : Multiset K} {s t : K}

/-- **The crystal identity for the removal of a box**: `b(Λ, s) a(Λ - s, s) = r_Λ(s)`. -/
theorem IsStates.mul_eq_rem (hx : B.IsStates E F Ψ x a b) (hΛ : Λ ∈ B.mem) (hs : s ∈ B.rem Λ) :
    b Λ s * a (Λ.erase s) s = B.res Λ s := by
  have h1 := hx.mul_eq _ (erase_mem hΛ hs) s (mem_add_erase hΛ hs)
  have h2 := B.res_cons _ (erase_mem hΛ hs) s (mem_add_erase hΛ hs)
  rw [cons_erase hΛ hs] at h1 h2
  rw [mul_comm, h1, h2]

/-- **The eigenvalue of `ψ_n`** on `x_Λ` is `∑_{s ∈ R(Λ)} b(Λ,s) a(Λ-s,s) sⁿ - ∑_{s ∈ A(Λ)} a(Λ,s) b(Λ+s,s) sⁿ`.
This is `[e_n, f₀] = ψ_n` on the diagonal; it follows from `a(Λ,s) b(Λ+s,s) = -r_Λ(s)`. -/
theorem IsStates.boxPsi_eq_sum (hx : B.IsStates E F Ψ x a b) (hΛ : Λ ∈ B.mem) (n : ℕ) :
    boxPsi ε₁ ε₂ χ Λ n = ∑ s ∈ B.rem Λ, b Λ s * a (Λ.erase s) s * s ^ n -
      ∑ s ∈ B.add Λ, a Λ s * b (s ::ₘ Λ) s * s ^ n := by
  rw [B.boxPsi_eq Λ hΛ n, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have h1 := hx.mul_eq _ (erase_mem hΛ hs) s (mem_add_erase hΛ hs)
    have h2 := B.res_cons _ (erase_mem hΛ hs) s (mem_add_erase hΛ hs)
    rw [cons_erase hΛ hs] at h1 h2
    linear_combination (s ^ n) * (h2 - h1)
  · refine Finset.sum_congr rfl fun s hs => ?_
    linear_combination (s ^ n) * hx.mul_eq Λ hΛ s hs

/-- **Adding a box** `h`. Let `σ₃ ≠ 0`. The eigenvalues of `ψ₀` and `ψ₁` do not change, that of `ψ₂` grows by two, and
the higher ones satisfy the recursion given by the relation between `ψ_i` and `e_j` (Gaiotto–Rapčák, (A.6)). -/
theorem boxPsi_cons_rec (hσ : sigma₃ ε₁ ε₂ ≠ 0) (χ : ℕ → K) (Λ : Multiset K) (h : K) :
    boxPsi ε₁ ε₂ χ (h ::ₘ Λ) 0 = boxPsi ε₁ ε₂ χ Λ 0 ∧ boxPsi ε₁ ε₂ χ (h ::ₘ Λ) 1 = boxPsi ε₁ ε₂ χ Λ 1 ∧
      boxPsi ε₁ ε₂ χ (h ::ₘ Λ) 2 = boxPsi ε₁ ε₂ χ Λ 2 + 2 ∧ ∀ k,
        (boxPsi ε₁ ε₂ χ (h ::ₘ Λ) (k + 3) - boxPsi ε₁ ε₂ χ Λ (k + 3)) -
          3 * h * (boxPsi ε₁ ε₂ χ (h ::ₘ Λ) (k + 2) - boxPsi ε₁ ε₂ χ Λ (k + 2)) +
          (3 * h ^ 2 + sigma₂ ε₁ ε₂) * (boxPsi ε₁ ε₂ χ (h ::ₘ Λ) (k + 1) - boxPsi ε₁ ε₂ χ Λ (k + 1)) -
          (h ^ 3 + sigma₂ ε₁ ε₂ * h) * (boxPsi ε₁ ε₂ χ (h ::ₘ Λ) k - boxPsi ε₁ ε₂ χ Λ k) -
          sigma₃ ε₁ ε₂ * (boxPsi ε₁ ε₂ χ (h ::ₘ Λ) k + boxPsi ε₁ ε₂ χ Λ k) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := boxPsi_singleton hσ (boxPsi_cons hσ χ h Λ)
  exact ⟨h0, h1, h2, fun k => by linear_combination h3 k⟩

/-- **`ee_diamond`.** For two different boxes `s`, `t` that can be added to `Λ`:
`a(Λ,s) a(Λ+s,t) P₋(t - s) = a(Λ,t) a(Λ+t,s) P₊(t - s)`. This is the quadratic relation between the `e_j`
(`BoxModel.exchange`). -/
theorem IsStates.ee_diamond (hx : B.IsStates E F Ψ x a b)
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hΛ : Λ ∈ B.mem) (hs : s ∈ B.add Λ) (ht : t ∈ B.add Λ)
    (hst : s ≠ t) :
    a Λ s * a (s ::ₘ Λ) t * ((t - s - ε₁) * (t - s - ε₂) * (t - s - eps₃ ε₁ ε₂)) =
      a Λ t * a (t ::ₘ Λ) s * ((t - s + ε₁) * (t - s + ε₂) * (t - s + eps₃ ε₁ ε₂)) := by
  have hmem := B.diamond Λ hΛ s t hst (cons_mem hΛ hs) (cons_mem hΛ ht)
  have hA : s ∈ B.add (t ::ₘ Λ) := (B.mem_add _ (cons_mem hΛ ht) s).mpr hmem
  have hA' : t ∈ B.add (s ::ₘ Λ) := (B.mem_add _ (cons_mem hΛ hs) t).mpr (Multiset.cons_swap s t Λ ▸ hmem)
  have hmem' : t ::ₘ s ::ₘ Λ ∈ B.mem := by rw [Multiset.cons_swap]; exact hmem
  have h := exchange hY.ee (w := x Λ) (A := B.add Λ) (A' := fun u => B.add (u ::ₘ Λ))
    (z := fun u => a Λ u • x (u ::ₘ Λ)) (y := fun u u' => (a Λ u * a (u ::ₘ Λ) u') • x (u' ::ₘ u ::ₘ Λ))
    (by simpa only [mul_smul] using hx.e Λ hΛ)
    (fun u hu j => by
      rw [map_smul, hx.e _ (cons_mem hΛ hu), Finset.smul_sum]
      exact Finset.sum_congr rfl fun u' _ => by module) hs ht hA' hA
  rw [smul_smul, smul_smul, Multiset.cons_swap s t Λ, eq_neg_iff_add_eq_zero, ← add_smul] at h
  have hc := (smul_eq_zero.mp h).resolve_right (hx.ne_zero _ hmem')
  simp only [eps₃] at hc ⊢
  linear_combination hc

/-- **`ff_diamond`.** For two different boxes `s`, `t` that can be removed from `Λ`:
`b(Λ,s) b(Λ-s,t) P₊(t - s) = b(Λ,t) b(Λ-t,s) P₋(t - s)`. This is the quadratic relation between the `f_j`, which is the
one between the `e_j` for the parameters `-ε₁`, `-ε₂`. -/
theorem IsStates.ff_diamond (hx : B.IsStates E F Ψ x a b)
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hΛ : Λ ∈ B.mem) (hs : s ∈ B.rem Λ) (ht : t ∈ B.rem Λ)
    (hst : s ≠ t) :
    b Λ s * b (Λ.erase s) t * ((t - s + ε₁) * (t - s + ε₂) * (t - s + eps₃ ε₁ ε₂)) =
      b Λ t * b (Λ.erase t) s * ((t - s - ε₁) * (t - s - ε₂) * (t - s - eps₃ ε₁ ε₂)) := by
  obtain ⟨Λ₀, hΛ₀, e⟩ := B.codiamond Λ hΛ s hs t ht hst
  have hes : Λ.erase s = t ::ₘ Λ₀ := by rw [e, Multiset.erase_cons_head]
  have het : Λ.erase t = s ::ₘ Λ₀ := by rw [e, Multiset.cons_swap, Multiset.erase_cons_head]
  have hR : t ∈ B.rem (Λ.erase s) := by
    rw [hes]
    exact (B.mem_rem _ (hes ▸ erase_mem hΛ hs) t).mpr ⟨Λ₀, hΛ₀, rfl⟩
  have hR' : s ∈ B.rem (Λ.erase t) := by
    rw [het]
    exact (B.mem_rem _ (het ▸ erase_mem hΛ ht) s).mpr ⟨Λ₀, hΛ₀, rfl⟩
  have h1 : (Λ.erase s).erase t = Λ₀ := by rw [hes, Multiset.erase_cons_head]
  have h2 : (Λ.erase t).erase s = Λ₀ := by rw [het, Multiset.erase_cons_head]
  -- the relation between the `f_j` is the one between the `e_j` for the parameters `-ε₁`, `-ε₂`
  have hF : ∀ i j, cubic (sigma₂ (-ε₁) (-ε₂)) F F i j - sigma₃ (-ε₁) (-ε₂) • anti (F i) (F j) = 0 := fun i j => by
    rw [show sigma₂ (-ε₁) (-ε₂) = sigma₂ ε₁ ε₂ by unfold sigma₂ eps₃; ring,
      show sigma₃ (-ε₁) (-ε₂) = -sigma₃ ε₁ ε₂ by unfold sigma₃ eps₃; ring, neg_smul, sub_neg_eq_add]
    exact hY.ff i j
  have h := exchange (ε₁ := -ε₁) (ε₂ := -ε₂) hF (w := x Λ) (A := B.rem Λ) (A' := fun u => B.rem (Λ.erase u))
    (z := fun u => b Λ u • x (Λ.erase u)) (y := fun u u' => (b Λ u * b (Λ.erase u) u') • x ((Λ.erase u).erase u'))
    (by simpa only [mul_smul] using hx.f Λ hΛ)
    (fun u hu j => by
      rw [map_smul, hx.f _ (erase_mem hΛ hu), Finset.smul_sum]
      exact Finset.sum_congr rfl fun u' _ => by module) hs ht hR hR'
  rw [smul_smul, smul_smul, h1, h2, eq_neg_iff_add_eq_zero, ← add_smul] at h
  have hc := (smul_eq_zero.mp h).resolve_right (hx.ne_zero _ hΛ₀)
  simp only [eps₃] at hc ⊢
  linear_combination hc

/-- The formula for `f_i E(p) x_Λ` of `BoxModel.exists_F_polyOp`, with the coefficients `γ(s, s')` for `s' ≠ s`. -/
private theorem exists_F_polyOp' (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hΛ : Λ ∈ B.mem)
    (hψ : ∀ n, Ψ n (x Λ) = boxPsi ε₁ ε₂ χ Λ n • x Λ) {β : K → K}
    (hF : ∀ j, F j (x Λ) = ∑ s ∈ B.rem Λ, (s ^ j * β s) • x (Λ.erase s))
    (hβ : ∀ s ∈ B.rem Λ, a (Λ.erase s) s * β s = B.res Λ s)
    (hE : ∀ s ∈ B.rem Λ, ∀ j, E j (x (Λ.erase s)) =
      ∑ s' ∈ B.add (Λ.erase s), (s' ^ j * a (Λ.erase s) s') • x (s' ::ₘ Λ.erase s)) :
    ∃ γ : K → K → K, (∀ s, γ s s = -B.res Λ s) ∧ (∀ s s', s' ≠ s → γ s s' = β s' * a (Λ.erase s') s) ∧
      ∀ i p, F i (polyOp E p (x Λ)) =
        ∑ s ∈ B.add Λ, p.eval s • ∑ s' ∈ B.rem (s ::ₘ Λ), (s' ^ i * γ s s') • x ((s ::ₘ Λ).erase s') := by
  classical
  obtain ⟨γ, hγ, hγ'⟩ : ∃ γ : K → K → K, (∀ s, γ s s = -B.res Λ s) ∧
      ∀ s s', s' ≠ s → γ s s' = β s' * a (Λ.erase s') s :=
    ⟨fun s s' => if s' = s then -B.res Λ s else β s' * a (Λ.erase s') s, fun _ => ite_eq_left rfl,
      fun _ _ h => ite_eq_right h⟩
  refine ⟨γ, hγ, hγ', fun i p => ?_⟩
  have h1 : polyOp (fun j => Ψ (j + i)) p (x Λ) =
      ∑ s ∈ B.rem Λ, p.eval s • s ^ i • B.res Λ s • x Λ + ∑ s ∈ B.add Λ, p.eval s • s ^ i • B.res Λ s • x Λ := by
    rw [← Finset.sum_union (B.disjoint Λ hΛ).symm]
    refine polyOp_apply_eq_sum (fun j => ?_) p
    rw [hψ, B.boxPsi_eq Λ hΛ, add_comm, ← Finset.sum_union (B.disjoint Λ hΛ).symm, Finset.sum_smul]
    exact Finset.sum_congr rfl fun s _ => by module
  have h2 : polyOp E p (F i (x Λ)) = ∑ s ∈ B.rem Λ, p.eval s • s ^ i • B.res Λ s • x Λ +
      ∑ s ∈ B.rem Λ, ∑ s' ∈ (B.add (Λ.erase s)).erase s,
        (s ^ i * β s * p.eval s' * a (Λ.erase s) s') • x (s' ::ₘ Λ.erase s) := by
    rw [hF, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [map_smul, polyOp_apply_eq_sum (y := fun s' => a (Λ.erase s) s' • x (s' ::ₘ Λ.erase s)) (by
      simpa only [mul_smul] using hE s hs), ← Finset.add_sum_erase _ _ (mem_add_erase hΛ hs), smul_add,
      Finset.smul_sum, cons_erase hΛ hs, ← hβ s hs]
    exact congrArg₂ _ (by module) (Finset.sum_congr rfl fun s' _ => by module)
  have h3 : ∑ s ∈ B.rem Λ, ∑ s' ∈ (B.add (Λ.erase s)).erase s,
        (s ^ i * β s * p.eval s' * a (Λ.erase s) s') • x (s' ::ₘ Λ.erase s) =
      ∑ s' ∈ B.add Λ, ∑ s ∈ (B.rem (s' ::ₘ Λ)).erase s',
        (s ^ i * β s * p.eval s' * a (Λ.erase s) s') • x (s' ::ₘ Λ.erase s) :=
    Finset.sum_comm' fun _ _ => mem_rem_and_mem_add_iff hΛ
  rw [F_polyOp hY, h1, h2, h3, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.add_sum_erase _ _ (mem_rem_cons hΛ hs), hγ, Multiset.erase_cons_head, smul_add, Finset.smul_sum,
    sub_eq_neg_add]
  refine congrArg₂ _ (by module) (Finset.sum_congr rfl fun s' hs' => ?_)
  have hne := Finset.ne_of_mem_erase hs'
  rw [hγ' s s' hne, Multiset.erase_cons_tail Λ hne.symm]
  module

variable [CharZero K]

/-- If `σ₃ ≠ 0` and `K` has characteristic zero, then the states `x_{Λ-s}`, `s ∈ R(Λ)`, are linearly independent. -/
private theorem IsStates.linearIndepOn_erase (hx : B.IsStates E F Ψ x a b) (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hΛ : Λ ∈ B.mem) :
    LinearIndepOn K (fun s => x (Λ.erase s)) (B.rem Λ : Set K) := by
  refine linearIndepOn_of_eigenvalues (fun s hs => hx.ne_zero _ (erase_mem hΛ hs))
    (fun s hs => hx.psi _ (erase_mem hΛ hs)) fun s hs s' hs' h => ?_
  refine (Multiset.cons_inj_left (Λ.erase s)).mp ?_
  rw [cons_erase hΛ hs, boxPsi_injective hσ χ h, cons_erase hΛ hs']

/-- **`ef_diamond`.** Let `σ₃ ≠ 0`, and let `K` have characteristic zero. Let `s` be a box that can be removed from `Λ`,
and let `t ≠ s` be a box that can be added to `Λ - s`. Then `t` can be added to `Λ`, `s` can be removed from `Λ + t`,
and `b(Λ,s) a(Λ-s,t) = a(Λ,t) b(Λ+t,s)`. This is `[e₀, f₀] = ψ₀` off the diagonal. -/
theorem IsStates.ef_diamond (hx : B.IsStates E F Ψ x a b)
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hΛ : Λ ∈ B.mem)
    (hs : s ∈ B.rem Λ) (ht : t ∈ B.add (Λ.erase s)) (hts : t ≠ s) :
    t ∈ B.add Λ ∧ s ∈ B.rem (t ::ₘ Λ) ∧ b Λ s * a (Λ.erase s) t = a Λ t * b (t ::ₘ Λ) s := by
  classical
  obtain ⟨hs'', ht'⟩ := (mem_rem_and_mem_add_iff (B := B) hΛ).mp ⟨hs, Finset.mem_erase.mpr ⟨hts, ht⟩⟩
  have hs' := Finset.mem_of_mem_erase hs''
  refine ⟨ht', hs', ?_⟩
  have hβ : ∀ u ∈ B.rem Λ, a (Λ.erase u) u * b Λ u = B.res Λ u := fun u hu => by
    have h1 := hx.mul_eq _ (erase_mem hΛ hu) u (mem_add_erase hΛ hu)
    have h2 := B.res_cons _ (erase_mem hΛ hu) u (mem_add_erase hΛ hu)
    rw [cons_erase hΛ hu] at h1 h2
    rw [h1, h2]
  obtain ⟨γ, -, hγ', hγF⟩ := exists_F_polyOp' hY hΛ (hx.psi Λ hΛ) (hx.f Λ hΛ) hβ fun u hu =>
    hx.e _ (erase_mem hΛ hu)
  have h1 := hγF 0 (Lagrange.basis (B.add Λ) id t)
  rw [sum_eval_basis_smul ht' (fun u => ∑ s' ∈ B.rem (u ::ₘ Λ), (s' ^ 0 * γ u s') • x ((u ::ₘ Λ).erase s')),
    polyOp_basis (hx.e Λ hΛ) ht', map_smul, hx.f _ (cons_mem hΛ ht'), Finset.smul_sum, ← sub_eq_zero,
    ← Finset.sum_sub_distrib] at h1
  have h2 := linearIndepOn_finset_iff.mp (hx.linearIndepOn_erase hσ (cons_mem hΛ ht'))
    (fun s' => a Λ t * b (t ::ₘ Λ) s' - γ t s') (Eq.trans (Finset.sum_congr rfl fun s' _ => by module) h1) s hs'
  rw [hγ' t s (Ne.symm hts), sub_eq_zero] at h2
  exact h2.symm

end BoxModel

/-- **Vandermonde.** If `∑_{i ∈ S} cᵢ xᵢᵏ = 0` for all `k` and `x` is injective on `S`, then `c` vanishes on `S`. -/
theorem eq_zero_of_sum_mul_pow {K ι : Type*} [Field K] {S : Finset ι} {x c : ι → K} (hx : Set.InjOn x S)
    (h : ∀ k : ℕ, ∑ i ∈ S, c i * x i ^ k = 0) : ∀ i ∈ S, c i = 0 := by
  classical
  intro t ht
  -- evaluate `∑ cᵢ p(xᵢ)` for the polynomial `p` that vanishes at the `xᵢ` with `i ≠ t`
  let p : K[X] := ∏ s ∈ S.erase t, (X - C (x s))
  have hp : ∀ i ∈ S, p.eval (x i) = if i = t then ∏ s ∈ S.erase t, (x t - x s) else 0 := by
    intro i hi
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    split_ifs with hit
    · rw [hit]
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hit, hi⟩) (sub_self _)
  have hsum : ∑ i ∈ S, c i * p.eval (x i) = 0 := by
    simp_rw [eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc ∑ i ∈ S, c i * (p.coeff k * x i ^ k) = p.coeff k * ∑ i ∈ S, c i * x i ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h k, mul_zero]
  have hne : ∏ s ∈ S.erase t, (x t - x s) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr fun hts => ?_
    obtain ⟨hst, hsS⟩ := Finset.mem_erase.mp hs
    exact hst (hx hsS ht hts.symm)
  have : ∑ i ∈ S, c i * p.eval (x i) = c t * ∏ s ∈ S.erase t, (x t - x s) := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hp i hi], Finset.sum_eq_single t]
    · simp
    · intro i _ hit; simp [hit]
    · intro h; exact absurd ht h
  rw [this] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hne

namespace BoxModel

open scoped Classical

variable {K M M' : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M'] {ε₁ ε₂ : K}
  {χ : ℕ → K} {B : BoxModel ε₁ ε₂ χ} {E F Ψ : ℕ → Module.End K M} {x : Multiset K → M} {a b : Multiset K → K → K}
  {E' F' Ψ' : ℕ → Module.End K M'} {x' : Multiset K → M'} {a' b' : Multiset K → K → K}

/-- **The diagonal change of basis.** Two systems of states for the same box model have amplitudes `a`, `a'` with
`a(Λ,s) μ_{Λ+s} = μ_Λ a'(Λ,s)` for numbers `μ_Λ ≠ 0`, `μ₀ = 1`. -/
theorem IsStates.exists_scale (hx : B.IsStates E F Ψ x a b) (hx' : B.IsStates E' F' Ψ' x' a' b')
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hY' : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E' F' Ψ') :
    ∃ μ : Multiset K → K, μ 0 = 1 ∧ (∀ Λ ∈ B.mem, μ Λ ≠ 0) ∧
      ∀ Λ ∈ B.mem, ∀ s ∈ B.add Λ, a Λ s * μ (s ::ₘ Λ) = μ Λ * a' Λ s := by
  choose! c hc using B.exists_rem
  -- the numbers `μ_Λ`, by recursion along the boxes `c Λ`
  let ν : ℕ → Multiset K → K := fun n => Nat.rec (fun _ => 1) (fun _ ν Λ =>
    ν (Λ.erase (c Λ)) * a' (Λ.erase (c Λ)) (c Λ) / a (Λ.erase (c Λ)) (c Λ)) n
  let μ : Multiset K → K := fun Λ => ν (Multiset.card Λ) Λ
  have hμ : ∀ Λ ∈ B.mem, Λ ≠ 0 →
      μ Λ = μ (Λ.erase (c Λ)) * a' (Λ.erase (c Λ)) (c Λ) / a (Λ.erase (c Λ)) (c Λ) := fun Λ hΛ h0 => by
    change ν (Multiset.card Λ) Λ = ν (Multiset.card (Λ.erase (c Λ))) _ * _ / _
    rw [← card_erase hΛ (hc Λ hΛ h0)]
  have hμ0 : ∀ Λ ∈ B.mem, μ Λ ≠ 0 := B.induction_on_boxes one_ne_zero fun Λ hΛ h0 ih => by
    have h1 := hc Λ hΛ h0
    rw [hμ Λ hΛ h0]
    exact div_ne_zero (mul_ne_zero (ih _ h1) (hx'.a_ne_zero _ (erase_mem hΛ h1) _ (mem_add_erase hΛ h1)))
      (hx.a_ne_zero _ (erase_mem hΛ h1) _ (mem_add_erase hΛ h1))
  -- every box that can be removed gives the same recursion
  have key : ∀ Λ ∈ B.mem, ∀ t ∈ B.rem Λ, μ Λ * a (Λ.erase t) t = μ (Λ.erase t) * a' (Λ.erase t) t := by
    refine B.induction_on_boxes (fun t ht => ?_) fun Λ hΛ h0 ih t ht => ?_
    · obtain ⟨_, -, h⟩ := (B.mem_rem 0 B.zero_mem t).mp ht
      exact absurd h Multiset.zero_ne_cons
    have hc0 := hc Λ hΛ h0
    by_cases htc : t = c Λ
    · subst htc
      rw [hμ Λ hΛ h0, div_mul_cancel₀ _ (hx.a_ne_zero _ (erase_mem hΛ hc0) _ (mem_add_erase hΛ hc0))]
    -- two different boxes `t` and `c Λ` can be removed: `Λ = t + c + Λ₀`
    obtain ⟨Λ₀, hΛ₀, e⟩ := B.codiamond Λ hΛ t ht (c Λ) hc0 htc
    set c₀ := c Λ with hc₀
    have het : Λ.erase t = c₀ ::ₘ Λ₀ := by rw [e, Multiset.erase_cons_head]
    have hec : Λ.erase c₀ = t ::ₘ Λ₀ := by rw [e, Multiset.cons_swap, Multiset.erase_cons_head]
    have hm1 : t ::ₘ Λ₀ ∈ B.mem := hec ▸ erase_mem hΛ hc0
    have hm2 : c₀ ::ₘ Λ₀ ∈ B.mem := het ▸ erase_mem hΛ ht
    have ht0 : t ∈ B.add Λ₀ := (B.mem_add _ hΛ₀ t).mpr hm1
    have hc1 : c₀ ∈ B.add Λ₀ := (B.mem_add _ hΛ₀ c₀).mpr hm2
    have hct : c₀ ∈ B.add (t ::ₘ Λ₀) := (B.mem_add _ hm1 c₀).mpr (by rw [Multiset.cons_swap, ← e]; exact hΛ)
    have htc' : t ∈ B.add (c₀ ::ₘ Λ₀) := (B.mem_add _ hm2 t).mpr (by rw [← e]; exact hΛ)
    -- the induction hypothesis for `Λ - c₀ = t + Λ₀` and `Λ - t = c₀ + Λ₀`
    have h1 := ih c₀ hc0 t (by rw [hec]; exact mem_rem_cons hΛ₀ ht0)
    have h2 := ih t ht c₀ (by rw [het]; exact mem_rem_cons hΛ₀ hc1)
    rw [hec, Multiset.erase_cons_head] at h1
    rw [het, Multiset.erase_cons_head] at h2
    -- the definition of `μ_Λ`
    have h3 : μ Λ * a (t ::ₘ Λ₀) c₀ = μ (t ::ₘ Λ₀) * a' (t ::ₘ Λ₀) c₀ := by
      rw [hμ Λ hΛ h0, ← hc₀, hec, div_mul_cancel₀ _ (hx.a_ne_zero _ hm1 _ hct)]
    -- the quadratic relations for both systems
    have e1 := hx.ee_diamond hY hΛ₀ ht0 hc1 htc
    have e2 := hx'.ee_diamond hY' hΛ₀ ht0 hc1 htc
    have hP : (c₀ - t + ε₁) * (c₀ - t + ε₂) * (c₀ - t + eps₃ ε₁ ε₂) ≠ 0 := by
      obtain ⟨s1, s2, s3⟩ := B.rem_sep Λ hΛ t ht c₀ hc0 htc
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h <;> [exact s1 (by linear_combination -h);
        exact s2 (by linear_combination -h); exact s3 (by linear_combination -h)]
    rw [het]
    have hk : (μ Λ * a (c₀ ::ₘ Λ₀) t - μ (c₀ ::ₘ Λ₀) * a' (c₀ ::ₘ Λ₀) t) *
        (a Λ₀ t * a (t ::ₘ Λ₀) c₀ * a Λ₀ c₀ * ((c₀ - t + ε₁) * (c₀ - t + ε₂) * (c₀ - t + eps₃ ε₁ ε₂))) = 0 := by
      linear_combination (a (c₀ ::ₘ Λ₀) t * a Λ₀ c₀ * ((c₀ - t + ε₁) * (c₀ - t + ε₂) * (c₀ - t + eps₃ ε₁ ε₂)) *
          a Λ₀ t) * h3 +
        (a (c₀ ::ₘ Λ₀) t * a Λ₀ c₀ * ((c₀ - t + ε₁) * (c₀ - t + ε₂) * (c₀ - t + eps₃ ε₁ ε₂)) *
          a' (t ::ₘ Λ₀) c₀) * h1 -
        (μ Λ₀ * a' Λ₀ t * a' (t ::ₘ Λ₀) c₀) * e1 -
        (a' (c₀ ::ₘ Λ₀) t * ((c₀ - t + ε₁) * (c₀ - t + ε₂) * (c₀ - t + eps₃ ε₁ ε₂)) * a Λ₀ t *
          a (t ::ₘ Λ₀) c₀) * h2 +
        (μ Λ₀ * a Λ₀ t * a (t ::ₘ Λ₀) c₀) * e2
    have hnz : a Λ₀ t * a (t ::ₘ Λ₀) c₀ * a Λ₀ c₀ * ((c₀ - t + ε₁) * (c₀ - t + ε₂) * (c₀ - t + eps₃ ε₁ ε₂)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hx.a_ne_zero _ hΛ₀ _ ht0) (hx.a_ne_zero _ hm1 _ hct))
        (hx.a_ne_zero _ hΛ₀ _ hc1)) hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right hnz)
  refine ⟨μ, rfl, hμ0, fun Λ hΛ s hs => ?_⟩
  have h := key _ (cons_mem hΛ hs) s (mem_rem_cons hΛ hs)
  rw [Multiset.erase_cons_head] at h
  rw [mul_comm, h]

variable [CharZero K]

/-- **Two systems of states that are bases are equivalent.** Let `σ₃ ≠ 0`, and let `K` have characteristic zero. The
linear isomorphism `x_Λ ↦ μ_Λ x'_Λ` intertwines the `e_j`, the `f_j` and the `ψ_j`. -/
theorem IsStates.exists_linearEquiv (hx : B.IsStates E F Ψ x a b) (hx' : B.IsStates E' F' Ψ' x' a' b')
    (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hY' : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E' F' Ψ')
    (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hsp : ⊤ ≤ Submodule.span K (Set.range fun Λ : B.mem => x Λ))
    (hsp' : ⊤ ≤ Submodule.span K (Set.range fun Λ : B.mem => x' Λ)) :
    ∃ (μ : Multiset K → K) (g : M ≃ₗ[K] M'), μ 0 = 1 ∧ (∀ Λ ∈ B.mem, μ Λ ≠ 0) ∧
      (∀ Λ ∈ B.mem, g (x Λ) = μ Λ • x' Λ) ∧ (∀ j, g.toLinearMap ∘ₗ E j = E' j ∘ₗ g.toLinearMap) ∧
      (∀ j, g.toLinearMap ∘ₗ F j = F' j ∘ₗ g.toLinearMap) ∧
      ∀ j, g.toLinearMap ∘ₗ Ψ j = Ψ' j ∘ₗ g.toLinearMap := by
  obtain ⟨μ, hμ0, hμ, hs⟩ := hx.exists_scale hx' hY hY'
  let bx : Module.Basis B.mem K M := .mk (hx.linearIndependent hσ) hsp
  let bx' : Module.Basis B.mem K M' := .mk (hx'.linearIndependent hσ) hsp'
  let u : B.mem → Kˣ := fun Λ => Units.mk0 (μ Λ) (hμ Λ Λ.2)
  let g : M ≃ₗ[K] M' := bx.equiv (bx'.unitsSMul u) (Equiv.refl _)
  have hg : ∀ Λ ∈ B.mem, g (x Λ) = μ Λ • x' Λ := fun Λ hΛ => by
    have h : x Λ = bx ⟨Λ, hΛ⟩ := by simp [bx]
    rw [h, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply]
    simp [bx', u]
  -- the `f`-amplitudes are related by the same numbers
  have hb : ∀ Λ ∈ B.mem, ∀ s ∈ B.rem Λ, b Λ s * μ (Λ.erase s) = μ Λ * b' Λ s := fun Λ hΛ s hs' => by
    have hΛ' := erase_mem hΛ hs'
    have hs'' := mem_add_erase hΛ hs'
    have h1 := hx.mul_eq _ hΛ' s hs''
    have h2 := hx'.mul_eq _ hΛ' s hs''
    have h3 := hs _ hΛ' s hs''
    rw [cons_erase hΛ hs'] at h1 h2 h3
    have ha' := hx'.a_ne_zero _ hΛ' s hs''
    refine mul_left_cancel₀ ha' ?_
    linear_combination (-b Λ s) * h3 + μ Λ * h1 - μ Λ * h2
  refine ⟨μ, g, hμ0, hμ, hg, fun j => bx.ext fun Λ => ?_, fun j => bx.ext fun Λ => ?_, fun j => bx.ext fun Λ => ?_⟩
  · have h : bx Λ = x Λ := by simp [bx]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, hg _ Λ.2, map_smul, hx.e _ Λ.2, hx'.e _ Λ.2,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs' => ?_
    rw [hg _ (cons_mem Λ.2 hs'), smul_smul, smul_smul]
    congr 1
    linear_combination (s ^ j) * hs _ Λ.2 s hs'
  · have h : bx Λ = x Λ := by simp [bx]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, hg _ Λ.2, map_smul, hx.f _ Λ.2, hx'.f _ Λ.2,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs' => ?_
    rw [hg _ (erase_mem Λ.2 hs'), smul_smul, smul_smul]
    congr 1
    linear_combination (s ^ j) * hb _ Λ.2 s hs'
  · have h : bx Λ = x Λ := by simp [bx]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, hg _ Λ.2, map_smul, hx.psi _ Λ.2, hx'.psi _ Λ.2,
      smul_comm (μ (Λ : Multiset K))]

end BoxModel

end W1Infinity.Yangian
