module

public import W1Infinity.BRST.Hook.Hat
public import VertexAlgebraTools.WeylModules.Freeness

/-!
# Commuting creation operators in the Drinfeld–Sokolov reduction with one Jordan block

The first column of the block consists of one index `r₀` of the block and the indices `u ∈ I` of `𝔤𝔩(M|L)`. The hatted
currents `Ê_{u,r₀}` have the degree zero, and those with even `u` are even fields that commute with each other. So for
every natural number `α` the letters `e_{u,m} = Ê_{u,r₀}(-m)`, `u` even and `1 ≤ m ≤ α`, are a family of commuting
creation operators in the sense of `LinearOPE.IsCommutingFamily`.

* `negRoots`, `isRootFamily_negRoots`: in the affine algebra of `𝔭`, with the list of operator products `negOPE p q Ψ`.
* `extRoots`, `isRootFamily_extRoots`: in the algebra of the hatted currents and the ghosts `c`, with the list
  `extOPE p q Ψ`.

The theorems of `VertexAlgebraTools.WeylModules.Freeness` then say that the Weyl modules of these algebras are free over
the polynomial algebra of the letters `e_{u,m}`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- The hatted current `Ê_{u,r_q}` has the degree zero, so it belongs to the affine algebra of `𝔭`. -/
theorem deg_root (hq : (q : ℕ) = 0) (u : I) : deg q ((.inr u : Row n I), (.inl q : Row n I)) ≤ 0 := by
  simp [deg, col, hq]

/-- An enumeration of the pairs `(u, m)` of an even index `u ∈ I` and of `1 ≤ m ≤ α`. -/
def rootIndex (α : ℕ) : Fin (evenCount p * α) ≃ {u : I // p u = Parity.even} × Fin α :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFinOfCardEq (by
    rw [evenCount, Fintype.card_subtype])).symm (Equiv.refl _))

/-- **The letters `e_{u,m} = Ê_{u,r₀}(-m)`**, `u ∈ I` even, `1 ≤ m ≤ α`, of the affine algebra of `𝔭`. -/
def negRoots (hq : (q : ℕ) = 0) (α : ℕ) (i : Fin (evenCount p * α)) : Neg I q × ℤ :=
  (⟨(.inr (rootIndex p α i).1.1, .inl q), deg_root q hq _⟩, -((rootIndex p α i).2.1 + 1 : ℕ))

/-- The letters `e_{u,m}` in the algebra of the hatted currents and the ghosts `c`. -/
def extRoots (hq : (q : ℕ) = 0) (α : ℕ) (i : Fin (evenCount p * α)) : (Neg I q ⊕ Pos I q) × ℤ :=
  (.inl (negRoots p q hq α i).1, (negRoots p q hq α i).2)

omit [Algebra ℚ K] in
/-- **The letters `e_{u,m}` are a family of commuting creation operators** of the affine algebra of `𝔭`
(`[E_{u r₀}, E_{v r₀}] = 0`). -/
theorem isRootFamily_negRoots (hq : (q : ℕ) = 0) (α : ℕ) : IsCommutingFamily (negOPE p q Ψ) (negRoots p q hq α) where
  neg i := by simp only [negRoots]; omega
  even i := by
    change p (rootIndex p α i).1.1 + Parity.even = Parity.even
    rw [(rootIndex p α i).1.2]
    rfl
  lin i j := by
    change (glBracket (rowParity (n := n) p) _ _).subtypeDomain _ = 0
    simp [glBracket, negRoots]
  inj i j h := by
    have h1 := congrArg (fun x : Neg I q × ℤ => x.1.1.1) h
    have h2 := congrArg Prod.snd h
    simp only [negRoots, Sum.inr.injEq] at h1 h2
    exact (rootIndex p α).injective (Prod.ext (Subtype.ext h1) (Fin.ext (by omega)))

omit [Algebra ℚ K] in
/-- The same in the algebra of the hatted currents and the ghosts `c`. -/
theorem isRootFamily_extRoots (hq : (q : ℕ) = 0) (α : ℕ) : IsCommutingFamily (extOPE p q Ψ) (extRoots p q hq α) where
  neg i := (isRootFamily_negRoots p q Ψ hq α).neg i
  even i := (isRootFamily_negRoots p q Ψ hq α).even i
  lin i j := by
    change ((negOPE p q Ψ).lin _ _).mapDomain Sum.inl = 0
    rw [(isRootFamily_negRoots p q Ψ hq α).lin i j, Finsupp.mapDomain_zero]
  inj i j h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact (isRootFamily_negRoots p q Ψ hq α).inj (Prod.ext (Sum.inl_injective h1) h2)

end W1Infinity.BRST.Hook
