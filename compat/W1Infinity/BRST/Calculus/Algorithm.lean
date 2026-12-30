module

public import VertexAlgebraTools.IndexCalculus.Algorithm

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.IndexCalculus.Algorithm`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calc
export VertexAlgebraTools.IndexCalculus (Op Poly RTerm Res Sig Term addExp addT argl bestOf bindOK bindT canonMap
  canonT cmode codeW comm1 dOps dT elimT findBest findDelta findSwap findTie freeSub freeSub1 insLab insertAll intEq
  isBound labOK lexLt listEq norm occurs okOp opEq opLt pairEq pairOK parl perms posL prod1 prodOK prodT renOK renT
  sameT scaleT sgIns sgMul sgNorm sgPair shf shiftT signT srtOf step step2 sub1 subL subO swapT used wt2)
end W1Infinity.Calc

namespace W1Infinity.Calc.Op
export VertexAlgebraTools.IndexCalculus.Op (l md mk r ty)
end W1Infinity.Calc.Op

namespace W1Infinity.Calc.Poly
export VertexAlgebraTools.IndexCalculus.Poly (add const insert mul mul1 smul)
end W1Infinity.Calc.Poly

namespace W1Infinity.Calc.RTerm
export VertexAlgebraTools.IndexCalculus.RTerm (cf dl mk op sg)
end W1Infinity.Calc.RTerm

namespace W1Infinity.Calc.Res
export VertexAlgebraTools.IndexCalculus.Res (fail more nf)
end W1Infinity.Calc.Res

namespace W1Infinity.Calc.Res.fail
export VertexAlgebraTools.IndexCalculus.Res.fail (elim)
end W1Infinity.Calc.Res.fail

namespace W1Infinity.Calc.Res.more
export VertexAlgebraTools.IndexCalculus.Res.more (elim)
end W1Infinity.Calc.Res.more

namespace W1Infinity.Calc.Res.nf
export VertexAlgebraTools.IndexCalculus.Res.nf (elim)
end W1Infinity.Calc.Res.nf

namespace W1Infinity.Calc.Sig
export VertexAlgebraTools.IndexCalculus.Sig (dv hw ls mk od ope0 ope1 rs)
end W1Infinity.Calc.Sig

namespace W1Infinity.Calc.Term
export VertexAlgebraTools.IndexCalculus.Term (cf dl lab mk ops sg)
end W1Infinity.Calc.Term
