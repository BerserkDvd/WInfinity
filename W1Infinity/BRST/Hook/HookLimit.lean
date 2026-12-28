module

public import W1Infinity.BRST.Hook.Reduction
public import W1Infinity.Boxes.PlanePartition

import W1Infinity.BRST.LevelLimit

/-!
# The bound for the invariants by the number of plane partitions

Let `M` and `L` be the numbers of even and odd indices. The space `hookInv K p n` consists of the invariants of
`𝔤𝔩(M|L)` that are formed with the letters `c_k₍₋ₘ₎`, `y_a₍₋ₘ₎`, `m ≥ 1`, and `x_a₍₋ₘ₎`, `m ≥ n + 1`. Here
`c_0, …, c_{n-1}` are commuting fields of the weights `1, …, n`, and `y_a`, `x_a` are free pairs of the weights one
and zero. This space gives an upper bound for the coset of the reduction. It is the space `heisPairInv κ p n` for `n`
currents of the level `κ = 0`. So its size is bounded by the general theorem `finrank_heisPairInv_le`:

* `finrank_hookInv_le`: the vectors of the conformal weight `w` in `hookInv K p n` form a finite dimensional space, and
  its dimension is at most the number of plane partitions with `w` boxes that do not contain the box `(L, M, M + n)`.

For irrational `Ψ = -ε₂/ε₁` this number is the dimension of the space of weight `w` in the corner algebra `Y_{L,M,M+n}`.
-/

@[expose] public section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Fock

/-- **The bound for the invariants.** Let `M` and `L` be the numbers of even and odd indices. The vectors of the
conformal weight `w` in `hookInv K p n` form a finite dimensional space. Its dimension is at most the number of plane
partitions with `w` boxes that do not contain the box `(L, M, M + n)`. -/
theorem finrank_hookInv_le {K : Type*} [Field K] [Algebra ℚ K] {k n : ℕ} (p : Fin k → Parity) (w : ℕ) :
    Module.Finite K ↥(hookInv K p n ⊓ (hookFreeWeight K p n).wtSpace (2 * w)) ∧
    Module.finrank K ↥(hookInv K p n ⊓ (hookFreeWeight K p n).wtSpace (2 * w)) ≤
      Nat.card {π : PlanePartition // π.size = w ∧ hookBox p n ∉ π.boxes} :=
  finrank_heisPairInv_le (w₁ := hookCurrentWeight K n) (w₂ := ghostWeight p) (.refl _) p rfl rfl (fun _ => rfl) w

end W1Infinity.BRST.Hook
