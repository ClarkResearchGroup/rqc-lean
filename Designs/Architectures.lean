import Architectures.AllToAll.AllToAllAnnealedStatement
import Architectures.AllToAll.AllToAllWitnessStatement
import Architectures.AllToAll.Annealed.Assembly
import Architectures.AllToAll.Annealed.IidK2
import Architectures.AllToAll.Annealed.MiddleFree
import Architectures.AllToAll.Annealed.MixSandwich
import Architectures.AllToAll.Annealed.Sectors
import Architectures.AllToAll.Annealed.Step1
import Architectures.AllToAll.CutUniform
import Architectures.AllToAll.RandomLayer.QuenchedK2
import Architectures.AllToAll.Witness.Assembly
import Architectures.Brickwork.BrickworkFree
import Architectures.Brickwork.BrickworkGapStatement
import Architectures.Brickwork.BrickworkK2
import Architectures.Brickwork.BrickworkProof
import Architectures.Brickwork.BrickworkStatement
import Architectures.Brickwork.NoOS
import Architectures.Brickwork.Numeric
import Architectures.Brickwork.WeakLogProof
import Architectures.Brickwork.WeakLogStatement
import Architectures.CompleteGraph.CompleteLogProof
import Architectures.CompleteGraph.CompleteLogStatement
import Architectures.CompleteGraph.PathCover
import Architectures.CompleteGraph.Seed
import Architectures.Expander.BlockMiddle.Assembly
import Architectures.Expander.BlockSweep
import Architectures.Expander.Cells.QSector
import Architectures.Expander.ExpanderLogProof
import Architectures.Expander.ExpanderLogStatement
import Architectures.Expander.ExpanderSingleLog
import Architectures.Expander.ExpanderSingleLogFree
import Architectures.Expander.ExpanderSingleLogStatement
import Architectures.Expander.Quotient
import Architectures.Expander.RandomEdgeExp.Assembly
import Architectures.Expander.RandomEdgeExp.Middle
import Architectures.Expander.RandomEdgeExp.QSectorW
import Architectures.Expander.RandomEdgeExpanderStatement
import Architectures.Expander.TileDefs
import Architectures.Expander.TileTree
import Architectures.Expander.Tiles
import Architectures.Expander.WinStatement
import Architectures.Grid.GridDBrickworkProof
import Architectures.Grid.GridDBrickworkStatement
import Architectures.Grid.GridDIso
import Architectures.Grid.GridDLW
import Architectures.Grid.GridDProof
import Architectures.Grid.GridIso
import Architectures.Grid.GridMatch
import Architectures.Grid.GridProof
import Architectures.Grid.GridStatement
import Architectures.Grid.LightconeProof
import Architectures.Grid.LightconeStatement
import Architectures.Grid.StrongProof
import Architectures.Grid.StrongStatement
import Architectures.Hypercube.HypercubeStatement
import Architectures.Hypercube.HypercubeWall
import Architectures.Hypercube.TheoremVHypercube
import Architectures.Matchings.Complete.RandomMatchings
import Architectures.Matchings.MatchingLayer
import Architectures.Matchings.TheoremVMatch
import Architectures.RandomEdges.ProofRandomEdgeProfile
import Architectures.RandomEdges.RandomEdge.Headline
import Architectures.RandomEdges.RandomEdgeExp.AnyGraph
import Architectures.RandomEdges.RandomEdgeExp.ArbMiddle
import Architectures.RandomEdges.RandomEdgeExp.ArbQSectorW
import Architectures.RandomEdges.RandomEdgeExpanderFree
import Architectures.RandomEdges.RandomEdgeGraphFree
import Architectures.RandomEdges.RandomEdgeGraphStatement
import Architectures.RandomEdges.RandomEdgeProfileStatement
import Architectures.Star.Compare
import Architectures.Star.StarFree
import Architectures.Star.StarStatement

/-! # Architectures

Umbrella of the `Architectures` library: strong 2-design and strong `k`-design corollaries for specific
architectures (all-to-all random pairs, star, expanders, the complete graph, random matchings, i.i.d. random
edges of a graph, brickwork, two- and `D`-dimensional grids, the hypercube). General `k = 2` results are in `Designs/K2/` (`BlockEquilibration`, `StrongDesign`), the
`k = 2 → k` lift in `Designs/Lift/` (`StrongKDesign`). Module names are `Architectures.<Architecture>.<...>`;
namespaces are those of the library the file came from. -/
