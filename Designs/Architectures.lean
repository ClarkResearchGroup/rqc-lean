import Architectures.Brickwork.BrickworkK2
import Architectures.Brickwork.BrickworkRelDesign
import Architectures.Expander.Quotient
import Architectures.Expander.TileDefs
import Architectures.Expander.Tiles
import Architectures.Grid.GridDBrickworkProof
import Architectures.Grid.GridDBrickworkStatement
import Architectures.Grid.GridDIso
import Architectures.Grid.GridDLW
import Architectures.Grid.GridDProof
import Architectures.Hypercube.HypercubeStatement
import Architectures.Hypercube.HypercubeWall
import Architectures.Matchings.Complete.MatchingDesign
import Architectures.Matchings.Complete.MatchingRelDesign
import Architectures.Matchings.Complete.MatchingRelOrder
import Architectures.Matchings.Complete.RandomMatchings
import Architectures.Matchings.Complete.SeedLaw
import Architectures.Matchings.MatchingLayer
import Architectures.RandomEdges.Depth
import Architectures.RandomEdges.DepthCascProof
import Architectures.RandomEdges.DepthCascStatement
import Architectures.RandomEdges.DepthStatement
import Architectures.RandomEdges.MatchedExpander
import Architectures.RandomEdges.MatchedExpanderCascProof
import Architectures.RandomEdges.MatchedExpanderCascStatement
import Architectures.Sweeps.ChosenBlock
import Architectures.Sweeps.ChosenDesign
import Architectures.Sweeps.ChosenDesignHalf
import Architectures.Sweeps.ChosenDesignSweep
import Architectures.Sweeps.ChosenProof
import Architectures.Sweeps.ChosenRows
import Architectures.Sweeps.ChosenRowsStatement
import Architectures.Sweeps.ChosenStatement
import Architectures.Sweeps.ChosenTiles
import Architectures.Sweeps.DiamMass
import Architectures.Sweeps.DiamPath
import Architectures.Sweeps.DiamPathProof
import Architectures.Sweeps.DiamPathStatement
import Architectures.Sweeps.DiamPathWeight
import Architectures.Sweeps.DiamProof
import Architectures.Sweeps.DiamRestart
import Architectures.Sweeps.DiamStatement
import Architectures.Sweeps.DiamSweep
import Architectures.Sweeps.Headline
import Architectures.Sweeps.HeadlineStatement
import Architectures.Sweeps.Profile
import Architectures.Sweeps.ProfileStatement
import Architectures.Sweeps.RowsSharp
import Architectures.Sweeps.RowsSharpStatement
import Architectures.Sweeps.SweepRows
import Architectures.Sweeps.TreeSlowProof
import Architectures.Sweeps.TreeSlowRecursion
import Architectures.Sweeps.TreeSlowStatement
import Architectures.Sweeps.TreeSlowSupport
import Architectures.Tree.Graph
import Architectures.Tree.GraphStatement
import Architectures.TwoDesign
import Architectures.TwoDesignStatement
import Architectures.Sweeps.DiamUnified
import Architectures.Sweeps.DiamUnifiedStatement

/-! # Architectures

Umbrella of the `Architectures` library: strong 2-design and strong `k`-design corollaries for specific
architectures (i.i.d. random edges of a graph, including all-to-all and star; expanders, the complete graph,
random matchings, trees, brickwork, `D`-dimensional grids, the hypercube). General `k = 2` results are in `Designs/K2/` (`BlockEquilibration`, `StrongDesign`), the
`k = 2 → k` lift in `Designs/Lift/` (`StrongKDesign`). Module names are `Architectures.<Architecture>.<...>`;
namespaces are those of the library the file came from. -/
