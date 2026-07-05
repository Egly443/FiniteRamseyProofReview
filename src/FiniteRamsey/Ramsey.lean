import FiniteRamsey.Bounds
import FiniteRamsey.GeneratedCertificates
import FiniteRamsey.Ramsey36.DegreeBounds
import FiniteRamsey.Ramsey36.CrossNeighbors
import FiniteRamsey.Ramsey36.DegreeFive
import FiniteRamsey.Ramsey36.BlueInternal
import FiniteRamsey.Ramsey36.SharedClique
import FiniteRamsey.Ramsey36.RedLabelCounts
import FiniteRamsey.Ramsey36.PairLabels
import FiniteRamsey.Ramsey36.MissingPairDegrees
import FiniteRamsey.Ramsey36.MissingPairNormalization
import FiniteRamsey.Ramsey36.LocalLabelRealization
import FiniteRamsey.Ramsey36.LocalLabels
import FiniteRamsey.Ramsey36.LocalSearch
import FiniteRamsey.Ramsey36.LocalBitmaskCore
import FiniteRamsey.Ramsey36.LocalBitmaskDecode
import FiniteRamsey.Ramsey36.LocalBitmaskCoverage
import FiniteRamsey.Ramsey36.GlobalNeighborhoods
import FiniteRamsey.Ramsey36.Normalization
import FiniteRamsey.Ramsey36.BlueMap
import FiniteRamsey.Ramsey36.Exact
import FiniteRamsey.SmallExamples
import FiniteRamsey.SmallExact
import FiniteRamsey.Task
import Mathlib.Data.Nat.Bitwise

/-!
# R(3,6) and related finite Ramsey exact proofs

Degree-counting, local obstruction, normalization, and exact Ramsey-number
proofs building on the core finite Ramsey API and small exact examples.
-/

namespace FiniteRamsey

open SimpleGraph

end FiniteRamsey
