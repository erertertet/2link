import TwoLink

/-!
Run with `lake env lean checks/ExternalDependencies.lean`.
The intermediate statements include earlier conditional reductions.
The final theorem signatures are checked in SliceDependencies.lean.
-/

open TwoLink TwoLink.Algebra TwoLink.External

-- The marked filling and capping stages of the surgery argument.
#print InitialFilling
#print CapChart
#check SurgerySpace.circle_step
#check StableState.correct
#check InitialFilling.correct
#check every_two_link_is_slice_of_filling
#check any_two_links_are_concordant_of_filling

-- Discharged inputs.
#check Published.okunSchreve
#check Published.OS.invariantRings
#check circleTriviality_four
#check exists_slicing_quotient
#check every_two_link_is_slice_of_cochran

-- The proof for the common prime quotient needs no universal rank comparison.
#check every_two_link_is_slice_of_expansion
#check any_two_links_are_concordant_of_expansion
#print axioms ResidualOrder.biorder
#print axioms Published.OrderedSeries.existence
#print axioms Published.linnell_of_residual
#print axioms Published.Augmentation.invertible
#print axioms prime_slicing_group_of_expansion
#print axioms every_two_link_is_slice_of_expansion
#print axioms any_two_links_are_concordant_of_expansion

-- Ordered rings and the two choices of sign.
#check Published.Ordered.okunSchreve_of_invariantRings
#print axioms Published.Ordered.CommonFraction.finite
#print axioms Published.Ordered.Tower.exhausted
#print axioms Published.Ordered.Stage.simultaneous
#print axioms Published.Ordered.okunSchreve_of_invariantRings

-- Complement and surgery.
#check complementFacts
#check linkGroup_meridional
#check complementFacts_of_product
#check ProductTube.meridional
#check complementFacts_of_tubes
#check LocalCochain.sphere_four
#check complementFacts_of_homology
#check cochran_of_surgery
#check surgery_sphere
#check correct_on_sphere
#check slice_of_prime_surgery
#print axioms simplyConnected_sphere
#print axioms ProductTube.connected
#print axioms ProductTube.compactCore
#print axioms VK.transport_of_local
#print axioms vanKampenExtension
#print axioms normalGenerators_of_tube
#print axioms complementFacts_of_tubes
#print axioms LocalCochain.sphere_four
#print axioms ProductTube.normalGenerators
#print axioms complementFacts_of_homology
#print axioms Hurewicz.hopf
#print axioms Hurewicz.hopfKernel
#print axioms Hurewicz.hurewiczTwo
#print axioms Radial.balls
#print axioms cochran_of_surgery
#print axioms slice_of_prime_surgery

-- Puncturing and gluing.
#check punctureAndGlue
#check concordant_of_slice
#check punctureAndGlue_of_inner_ball
#check Polar.punctureAndGlue_of_round
#check concordance_of_round_position
#print axioms interior_normal_form
#print axioms Polar.polarImmersion
#print axioms Glue.concordance
#print axioms Polar.roundPosition
#print axioms punctureAndGlue_of_inner_ball
#print axioms Polar.punctureAndGlue_of_round
#print axioms slice_of_invariant_rings
#print axioms concordance_of_round_position

#print axioms Published.OS.Crossed.eval_injective
#print axioms Published.OS.Crossed.finite_decomposition
#print axioms Published.OS.Crossed.ore
#print axioms Published.OS.Crossed.clear

#print axioms Polar.Disk.local_step
#print axioms Polar.relativeDisk
#print axioms Polar.roundPosition_of_commonBall

#print axioms Published.OS.clear_expansion
#print axioms Published.OS.expand_inv
#print axioms Published.OS.Layers.Has.inv
#print axioms Published.OS.expand_sum_coeff

#print axioms Frame.frame_range
#print axioms Frame.normalMap_smooth
#print axioms Frame.offset_chart
#print axioms TubeRadius.globalize
#print axioms Polar.Disk.extend_germs
#print axioms Polar.Disk.linear_extends

#print axioms LocalCochain.edges
#print axioms LocalCochain.Integrates.unique
#print axioms VK.Transport.lift
#print axioms LocalCochain.exact_of_overlap
#print axioms LocalCochain.exact_on_open

#print axioms TubeRadius.regular_global
#print axioms normalTube

#print axioms LocalCochain.cyclic_exact
#print axioms LocalCochain.h₂_zero_of_restriction
#print axioms ProductTube.angular
#print axioms ProductTube.group_h₂

#print axioms Puncture.exists_view
#print axioms Puncture.Perspective.regular
#print axioms Puncture.Perspective.separate
#print axioms Polar.Motion.localize
#print axioms Polar.Motion.match_points

#print axioms Published.OS.Filtration.tower
#print axioms Published.OS.Filtration.exhaustion

#print axioms ProductTube.extend_monodromy
#print axioms ProductTube.winding
#print axioms ProductTube.basis
#print axioms ProductTube.meridional
#print axioms complementFacts_of_product

#print axioms Published.OS.expand_pair_coeff
#print axioms Published.OS.expand_cut
#print axioms Published.OS.Filtration.restricts_of

#print axioms Polar.Motion.match_germs
#print axioms Puncture.layer_embedding
#print axioms Puncture.SmallBall.round

#print axioms VK.discrete_trivial
#print axioms PlaneFrame.sign_mul
#print axioms PlaneFrame.orient
#print axioms productTube_of_triviality
#print axioms productTube

#print axioms Published.OS.characters
#print axioms Published.OS.Direction.prod
#print axioms Published.OS.filtration

#print axioms Published.OS.complete
#print axioms Published.OS.Complete.kernel_eq
#print axioms Published.OS.Complete.layers

#print axioms Puncture.exists_projection
#print axioms Puncture.Projection.radius
#print axioms Puncture.exists_width
#print axioms Puncture.Projection.Background.good
#print axioms Puncture.Projection.Background.hit

#print axioms roundPosition
#print axioms punctureAndGlue
#print axioms concordant_of_slice

#print axioms Published.OS.invariantRings
#print axioms Published.okunSchreve

#print axioms CircleAtlas.of_homotopy
#print axioms circleTriviality_four
#print axioms hasProductTube
#print axioms linkGroup_meridional
#print axioms complementFacts

#print axioms TwoLink.Singular.d_triangle
#print axioms TwoLink.Singular.d_tetrahedron
#print axioms TwoLink.Singular.d_push
#print axioms Hur.Horn.fill

#print axioms SimplexSphere.quotient
#print axioms sphereTriangle_descend

#print axioms TwoLink.Singular.Compare.equiv
#print axioms TwoLink.Singular.classOf_surjective
#print axioms TwoLink.Singular.push_classOf
#print axioms TwoLink.Singular.class_eq_iff

#print axioms Hur.Spherical.add
#print axioms Hur.Spherical.neg
#print axioms Hur.score_tetra
#print axioms Hur.Sweep.quotient

#print axioms GP.allowed_dense
#print axioms GP.perturb
#print axioms GP.step
#print axioms GP.finite_step
#print axioms GP.perturb_cover

#print axioms sphere_null
#print axioms sphere_two_four_null
#print axioms GP.general_position
#print axioms GP.sphere_embedding

#print axioms Hur.realize
#print axioms Hur.score_boundary
#print axioms Hur.barScore_cocycle
#print axioms Hur.prism

#print axioms TwoLink.Singular.d_sd
#print axioms TwoLink.Singular.d_homotopy

#print axioms Hur.prism_chain
#print axioms Hur.kernel_sphere
#print axioms Hur.sphereClass_unit
#print axioms Hur.hopfKernel

#print axioms GP.collar_open
#print axioms GP.push_interior
#print axioms GP.generalPosition

#print axioms TwoLink.Singular.small_representative
#print axioms TwoLink.Singular.small_filling

#print axioms sphere_h₂_zero
#print axioms prime_representative
#print axioms surgery_sphere
#print axioms correct_on_sphere
#print axioms product_of_endTheory

#print axioms TwoLink.Singular.Cover.mem_range_δ
#print axioms TwoLink.Singular.Cover.δ_eq_zero
#print axioms TwoLink.Singular.Cover.sum_eq_zero
#print axioms TwoLink.Singular.Cover.equiv

#print axioms FrameTube.Stable.comp
#print axioms FrameTube.Germ.exists_positive
#print axioms FrameTube.Germ.derivative

#print axioms Thom.detect
#print axioms Thom.OneCocycle.homotopic
#print axioms Thom.OneCocycle.potential

#print axioms FrameTube.product_tube
#print axioms FrameTube.tube

#print axioms OpenJoin.left_open
#print axioms OpenJoin.right_open
#print axioms OpenJoin.descend_continuous
#print axioms OpenJoin.hausdorff

#print axioms Thom.OneOn.normalized
#print axioms Thom.zero_of_local
#print axioms Thom.propagate

#print axioms TwoLink.Singular.sphereTop
#print axioms TwoLink.Singular.orientation₂

#print axioms OpenJoin.manifold
#print axioms OpenJoin.left_local
#print axioms OpenJoin.right_local

#print axioms FrameTube.straighten
#print axioms FrameTube.complete_frame

#print axioms Thom.align
#print axioms Thom.Box.patch
#print axioms Thom.criterion
#print axioms Thom.Box.initial

#print axioms TwoLink.Singular.Cover.δ_natural
#print axioms TwoLink.Singular.Product.vertical_kernel
#print axioms TwoLink.Singular.Product.coordinate_spheres

#print axioms OpenImmersion.isOpen
#print axioms OpenImmersion.inverse
#print axioms OpenImmersion.localDiffeomorph

#print axioms SurgerySpace.flip_flip
#print axioms SurgerySpace.flip_smooth
#print axioms SurgerySpace.polar

#print axioms FrameTube.tube_of_stable
#print axioms FrameTube.framable_of_marked_stable
#print axioms FrameTube.framable_of_stable
#print axioms FrameTube.framable_of_open

#print axioms SurgerySpace.Tube.keep_eq_insert
#print axioms SurgerySpace.Tube.keep_open
#print axioms SurgerySpace.Tube.insert_open
#print axioms SurgerySpace.Tube.hausdorff

#print axioms SurgerySpace.neighborhood
#print axioms SurgerySpace.Tube.manifold
#print axioms SurgerySpace.Tube.keep_local
#print axioms SurgerySpace.Tube.insert_local

#print axioms TwoLink.Singular.Cut.Tube.parallel_push
#print axioms TwoLink.Singular.Cut.Tube.surjective
#print axioms TwoLink.Singular.Cut.Tube.kernel

#print axioms TwoLink.Singular.Cut.swap

#print axioms SurgerySpace.Tube.keep_interior
#print axioms SurgerySpace.Tube.frontier_eq
#print axioms SurgerySpace.Tube.compact

#print axioms FrameTube.Stable.push
#print axioms FrameTube.Stable.pull

#print axioms Thom.interior_flat
#print axioms Thom.collar_off
#print axioms Thom.boundary_chart
#print axioms Thom.flat_all

#print axioms Thom.surjective
#print axioms prime_inclusion_surjective
#print axioms prime_surgery_representative

#print axioms FrameTube.FramedOn.across_tube
#print axioms FrameTube.FramedOn.pull
#print axioms FrameTube.FramedOn.framable

#print axioms SurgerySpace.Tube.transfer_local
#print axioms SurgerySpace.Tube.undo_local
#print axioms SurgerySpace.Tube.framed

#print axioms GP.general_position_of_le
#print axioms GP.circle_position
#print axioms GP.circle_embedding

#print axioms TwoLink.Singular.finite_inclusion
#print axioms TwoLink.Singular.finite_homology

#print axioms GP.circle_outside

#print axioms TwoLink.Singular.finite_cobordism

#print axioms SurgerySpace.Tube.modified_continuous
#print axioms SurgerySpace.Tube.extend_map

#print axioms Diag.patch
#print axioms Diag.glue

#print axioms FrameTube.circle_tube_of_stable

#print axioms TwoLink.Singular.Local.glue
#print axioms TwoLink.Singular.Local.bdy_union
#print axioms TwoLink.Singular.Local.bdy_of_points
#print axioms TwoLink.Singular.Local.patch

#print axioms Diag.boundaryClass_zero_iff
#print axioms Diag.boundaryClass_surjective
#print axioms Diag.boundaryClass_natural

#print axioms SurgerySpace.Shrink.pos
#print axioms SurgerySpace.Shrink.near
#print axioms SurgerySpace.Tube.collar
#print axioms SurgerySpace.Tube.Collar.disjoint

#print axioms Diag.local_vanish
#print axioms Diag.index_zero
#print axioms Diag.index_surjective
#print axioms Diag.Chart.small_square
#print axioms Diag.Chart.projection_val

#print axioms TwoLink.Singular.Local.Generator.transition
#print axioms TwoLink.Singular.Local.orient
#print axioms TwoLink.Singular.Local.fundamental

#print axioms FrameTube.Match.columns
#print axioms FrameTube.Match.fit

#print axioms PathCover.onto
#print axioms PathCover.extend
#print axioms PathCover.bijective
#print axioms SurgerySpace.Tube.exterior_group
#print axioms SurgerySpace.Tube.exterior_simple
#print axioms SurgerySpace.Tube.fill_simple

#print axioms Diag.diagonal_vanish
#print axioms Diag.Chart.small_section
#print axioms Diag.Chart.orient

#print axioms Diag.thom
#print axioms Diag.IsThom.zero_iff
#print axioms Diag.IsThom.slice_zero_iff

#print axioms TwoLink.Singular.Collar.equivalence
#print axioms TwoLink.Singular.Collar.simplyConnected
#print axioms TwoLink.Singular.Collar.retract_off

#print axioms SurgerySpace.Domain.group
#print axioms SurgerySpace.Domain.simple_of_base
#print axioms SurgerySpace.Domain.group_of_base

#print axioms TwoLink.Singular.Local.top_exists
#print axioms TwoLink.Singular.Local.shell_top

#print axioms Diag.Reflection.antipodal_push
#print axioms Diag.IsThom.alternating
#print axioms Diag.alternating_thom

#print axioms SurgerySpace.Site.ends
#print axioms SurgerySpace.Site.mark_exists
#print axioms SurgerySpace.Site.simple
#print axioms SurgerySpace.Site.body

#print axioms FrameTube.Product.matching_twist
#print axioms FrameTube.Product.StableOn.matched_tube

#print axioms SurgerySpace.Site.filling
#print axioms SurgerySpace.Site.outside
#print axioms SurgerySpace.Site.group

#print axioms TwoLink.Singular.Collar.fundamental_chain
#print axioms TwoLink.Singular.Collar.shell_boundary
#print axioms TwoLink.Singular.Collar.shell_ends

#print axioms SurgerySpace.Middle.connected
#print axioms SurgerySpace.Middle.framed
#print axioms SurgerySpace.Middle.marked
#print axioms SurgerySpace.Middle.exchange
#print axioms SurgerySpace.Middle.cut

#print axioms Singular.Cross.Op.natural
#print axioms Singular.Cross.Op.inside
#print axioms Singular.Cross.d_s22
#print axioms Singular.Cross.d_s23
#print axioms Singular.Cross.d_s32
#print axioms Singular.Cross.d_s33
#print axioms Singular.Cross.swap_s23

#print axioms StableState.operate
#print axioms StableState.stage
#print axioms StableState.correct

#print axioms FrameTube.Transition.flip_vector
#print axioms FrameTube.Transition.extend_matrix

#print axioms Singular.Cap.cap_d
#print axioms Singular.Cap.split_kernel
#print axioms Singular.Cap.representative

#print axioms Singular.Cross.descent_equiv
#print axioms Singular.Cross.pair_nonzero
#print axioms Singular.Cross.sphere_nonzero

#print axioms SurgerySpace.Tube.codim_group
#print axioms SurgerySpace.Tube.codim_simple
#print axioms SurgerySpace.Domain.codim_simple
#print axioms SurgerySpace.Domain.both_connected

#print axioms Singular.Cross.disk_nonzero
#print axioms Singular.Cross.slide
#print axioms Singular.Cross.Form.exists_form
#print axioms Singular.Cross.Form.disjoint
#print axioms Singular.Cross.Form.boundary
#print axioms Singular.Cross.Form.core_disk

#print axioms FrameTube.Product.StableOn.glue
#print axioms FrameTube.Transition.circle_extension
#print axioms SurgerySpace.Tube.stable_of_matched
#print axioms SurgerySpace.stable_circle_surgery

#print axioms Singular.Cap.free_step

#print axioms Singular.Cross.intersection
#print axioms Singular.Cross.isotropic
#print axioms Singular.Collar.isotropic
#print axioms StableState.operates
#print axioms StableState.step
#print axioms slice_of_stable_state

#print axioms SurgerySpace.Kills.homotopic
#print axioms SurgerySpace.RepresentsLoop.homotopic
#print axioms SurgerySpace.represents_loop
#print axioms SurgerySpace.circle_outside
#print axioms FrameTube.Product.StableOn.framedOn

#print axioms Thom.interior_model
#print axioms Thom.boundary_model
#print axioms fg_of_compact_source_nhds
#print axioms fg_of_compact_core_nhds

#print axioms SurgerySpace.Domain.extend
#print axioms SurgerySpace.Domain.restrict
#print axioms SurgerySpace.Domain.circle_group
#print axioms SurgerySpace.Site.simple_circle
#print axioms SurgerySpace.Site.kill
#print axioms SurgerySpace.circle_step

#print axioms Uncap.extend
#print axioms Uncap.standard
#print axioms Uncap.straighten
#print axioms Uncap.invert_regular
#print axioms Uncap.ray_regular
#print axioms Uncap.ray_injective

#print axioms SurgerySpace.kernel_insert
#print axioms SurgerySpace.circle_finite
#print axioms SurgerySpace.mark_exterior
#print axioms mark_prime_exterior

#print axioms CapEnds.Attachment.keep_local
#print axioms CapEnds.Attachment.cap_local
#print axioms CapEnds.Attachment.lift_glue
#print axioms CapEnds.Attachment.simple
#print axioms CapEnds.Attachment.h2

#print axioms Uncap.slice_of_patch
#print axioms Uncap.slice

#print axioms Exterior.Chart.push
#print axioms Exterior.Chart.exists_push
#print axioms Exterior.compact_core

#print axioms CapEnds.compact
#print axioms CapEnds.simple
#print axioms CapEnds.h2
#print axioms CapEnds.capped
#print axioms CapEnds.exists_capped

#print axioms Exterior.sphere_chart
#print axioms Exterior.compact_core_filling
#print axioms Exterior.path_connected
#print axioms Exterior.fg

#print axioms InitialFilling.marked
#print axioms InitialFilling.correct
#print axioms InitialFilling.slice
#print axioms every_two_link_is_slice_of_filling
#print axioms any_two_links_are_concordant_of_filling

#print axioms Engulf.exists_stretch
#print axioms Engulf.Cell.transfer
#print axioms Engulf.patch_of_cover

#print axioms Milnor.step_valid
#print axioms Milnor.contractible
#print axioms Milnor.quotient_cover
#print axioms Milnor.group
#print axioms Milnor.group_lift

#print axioms HigherHur.Table.symmetry
#print axioms HigherHur.Table.alternating
#print axioms HigherHur.Based.horn
#print axioms HigherHur.Based.caps_of_zero

#print axioms Sard.flat_null
#print axioms Sard.inverse_chart
#print axioms Sard.scalar_chart
#print axioms Sard.regular_open

#print axioms Milnor.simplex_lifts
#print axioms Milnor.related
#print axioms Milnor.unique
#print axioms Milnor.projective
#print axioms Milnor.exact_next
#print axioms Milnor.resolution

#print axioms Sard.critical_values_null

#print axioms HigherHur.null_two
#print axioms HigherHur.null_three
#print axioms HigherHur.null_four

#print axioms Engulf.Grid.shift_limit
#print axioms Engulf.Grid.shift_kernel
#print axioms Engulf.Grid.shift_bound

#print axioms Milnor.orbit_diff
#print axioms Milnor.vanishing
#print axioms Milnor.prime_vanishing

#print axioms HigherHur.extend_four
#print axioms HigherHur.hurewiczTwo

#print axioms Sard.dense_mregular
#print axioms Sard.MRegular.finite
#print axioms Sard.critical_values_null_manifold

#print axioms Engulf.Cutoff.solve_smooth
#print axioms Engulf.Cutoff.kernel
#print axioms Polar.Motion.of_compact_support
#print axioms Engulf.push

#print axioms RelativeSmooth.refine_map
#print axioms RelativeSmooth.regularize_ball

#print axioms Milnor.rows
#print axioms Milnor.Rows.classify_map
#print axioms Milnor.Rows.homotopic

#print axioms Sard.product_chart
#print axioms Sard.finite_charts
#print axioms Engulf.Thin.image
#print axioms Engulf.Thin.inter_closed

#print axioms MeridianAttach.inside_open
#print axioms MeridianAttach.disk_closed
#print axioms MeridianAttach.disk_unique
#print axioms MeridianAttach.retract_disk
#print axioms MeridianAttach.retract_base

#print axioms Sard.critical_values_null_order
#print axioms Sard.critical_values_null_at
#print axioms Sard.ae_regular_at
#print axioms Sard.dense_regular_at

#print axioms Milnor.Rows.split_factor
#print axioms Meridian.kills_product
#print axioms Meridian.test
#print axioms Meridian.normal

#print axioms Engulf.Mesh.motion
#print axioms Engulf.Mesh.joint
#print axioms Engulf.Mesh.collapse
#print axioms Engulf.Mesh.thin_bad
#print axioms Engulf.Mesh.thin_good

#print axioms Meridian.attaching_maps
#print axioms Meridian.classifier

#print axioms MeridianAttach.equivalence
#print axioms MeridianAttach.Stage.Built.extend
#print axioms MeridianAttach.simple

#print axioms Engulf.transverse

#print axioms Meridian.Classifier.straighten
#print axioms Meridian.Classifier.boundary
#print axioms Meridian.Classifier.Boundary.centre_iff
#print axioms Meridian.Classifier.Boundary.extend
#print axioms Meridian.Classifier.Boundary.marking

#print axioms Engulf.Mesh.diagram
#print axioms Engulf.Mesh.graph_mem

#print axioms Engulf.exists_cell_in
#print axioms Engulf.exists_cell

#print axioms MeridianAttach.vanish
#print axioms Meridian.Classifier.vanish
#print axioms Meridian.extension
#print axioms Meridian.Classifier.Boundary.Extension.compact_band
#print axioms Meridian.Classifier.Boundary.Extension.coords_on_ray

#print axioms Engulf.Compression.exists_compression
#print axioms Engulf.pairCover

#print axioms RegularLevel.embedding
#print axioms RegularLevel.lift_smooth

#print axioms Meridian.pasteFamily
#print axioms Meridian.Classifier.Boundary.Extension.collar_submersion
#print axioms Meridian.Classifier.Boundary.Extension.adjust
#print axioms Meridian.Classifier.Boundary.Extension.Adjustment.disk_iff
#print axioms Meridian.Classifier.Boundary.Extension.Adjustment.ray

#print axioms RegularLevel.normal_frame
#print axioms RegularLevel.seed
#print axioms RegularLevel.inverse_near_compact
#print axioms RegularLevel.exact_lift

#print axioms smoothProductTube
#print axioms ProductTube.smoothInv
#print axioms ProductTube.localDiffeo

#print axioms Meridian.trace
#print axioms Meridian.Trace.disjoint
#print axioms Meridian.Trace.boundary
#print axioms Meridian.Trace.exterior_mark
#print axioms Meridian.Trace.normal_value

#print axioms RegularLevel.relative_tube
#print axioms Meridian.Trace.framed_tube
#print axioms Meridian.Trace.FramedTube.norm_le_iff
#print axioms Meridian.Trace.FramedTube.on_ray

#print axioms Engulf.box_frontier
#print axioms Engulf.Tile.grow

#print axioms Engulf.engulfs_of_plates
#print axioms Engulf.chart_of_plates
#print axioms Engulf.capChart_of_plates

#print axioms Meridian.Trace.atlas
#print axioms Meridian.Trace.Atlas.full_iff
#print axioms Meridian.Trace.Atlas.separated
#print axioms Meridian.Trace.FramedTube.inv_smooth

#print axioms Engulf.Sweep.Family.push
#print axioms Engulf.add_point
#print axioms Engulf.Sweep.Arc.engulf

#print axioms Engulf.Sweep.prism_fill
#print axioms Engulf.Sweep.continuous_move

#print axioms Hollow.body
#print axioms Hollow.stable
#print axioms Meridian.Trace.gap
#print axioms Meridian.Trace.hole
#print axioms Meridian.Trace.Hole.region_disk
#print axioms Meridian.Trace.Hole.interior_disk

#print axioms Meridian.Trace.start
#print axioms Meridian.Trace.State.finish
#print axioms Meridian.Trace.State.rim

#print axioms Engulf.Sweep.smooth_relative

#print axioms Engulf.Sweep.Regular.stable
#print axioms Engulf.Sweep.Sheet.slide

#print axioms SurgerySpace.Tube.Replacement.extend
#print axioms Meridian.Trace.State.Tangent.patch_center
#print axioms Meridian.Trace.State.Tangent.surgery
#print axioms Meridian.Trace.State.Tangent.changed
#print axioms Meridian.Trace.State.Tangent.other

#print axioms Engulf.Sweep.regular_relative
#print axioms Engulf.engulf_homotopy

#print axioms Engulf.Sweep.ae_few
#print axioms Engulf.Sweep.Bridge.transfer
#print axioms Engulf.Sweep.MovePatch.often_bad

#print axioms Morse.approximate
#print axioms Morse.MorseOn.finite

#print axioms Engulf.Sweep.movePatch_at

#print axioms Engulf.engulfs
#print axioms Engulf.add_square
#print axioms capChart
#print axioms InitialFilling.smoothlySlice
#print axioms every_two_link_is_slice_of_initial
#print axioms any_two_links_are_concordant_of_initial

#print axioms Morse.relative

#print axioms Morse.Shift.complete

#print axioms NormalShift.Step.at_point
#print axioms NormalShift.uniform

#print axioms NormalShift.regular_uniform
#print axioms Meridian.Trace.Hole.regular
#print axioms Meridian.Trace.State.translations
#print axioms Meridian.Trace.start_regular

#print axioms Morse.Shift.graph_local
#print axioms Morse.Shift.step

#print axioms Morse.regular_band

#print axioms Spin.root_choice
#print axioms Spin.square
#print axioms Spin.twice

#print axioms Meridian.Trace.State.slice_of_balls
#print axioms Meridian.Trace.part_frontier
#print axioms Meridian.Trace.Hole.sheet
#print axioms Meridian.Trace.family

#print axioms Spin.dichotomy

#print axioms Morse.Nondegenerate.normal

#print axioms Morse.relative_band

#print axioms FibreBody.Site.result
#print axioms FibreBody.Site.keep_int
#print axioms FibreBody.Site.side_rim

#print axioms thick_injective
#print axioms Meridian.Trace.State.Sheet.thicken_immersion
#print axioms Meridian.Trace.State.Sheet.at_site

#print axioms Meridian.Trace.State.compatible_or_twisted
#print axioms SurgerySpace.Site.twisted
#print axioms FibreBody.Site.twisted

#print axioms Morse.Normal.wallModel
#print axioms Morse.Normal.small_product

#print axioms PlanePair.polar_plane
#print axioms PlanePair.polar_band
#print axioms Meridian.Trace.State.Sheet.ambient_embedding
#print axioms Meridian.Trace.State.Sheet.admissible_or_twisted

#print axioms Meridian.Trace.State.Sheet.collar
#print axioms Meridian.Trace.State.Sheet.height

#print axioms Morse.Level.embedding
#print axioms Morse.Level.bandHomeomorph
#print axioms Morse.Level.transport

#print axioms PlanePair.belt_section
#print axioms Meridian.Trace.State.Sheet.Lift.regular

#print axioms Spin.homotopy_of_continuous
#print axioms Spin.inverse_iff
#print axioms Spin.comp_iff

#print axioms FibreBody.Height.rimDiffeo
#print axioms FibreBody.Height.near_top

#print axioms Meridian.Trace.State.Sheet.Lift.injective
#print axioms Meridian.Trace.State.Sheet.Lift.sheet
#print axioms Meridian.Trace.State.Sheet.Lift.other

#print axioms Spin.trans_null
#print axioms Spin.compose_iff
#print axioms Spin.character

#print axioms Meridian.Trace.pieces_finite
#print axioms Meridian.Trace.part_connected_iff
#print axioms Meridian.Trace.split_points

#print axioms Morse.Hyperbola.cap_flip
#print axioms Morse.Hyperbola.cap_flip_reverse
#print axioms Morse.Face.tube

#print axioms Meridian.Trace.Family.realize
#print axioms Meridian.Trace.Family.surgery
#print axioms Meridian.Trace.Family.initial

#print axioms Morse.Normal.surgery
#print axioms Morse.Crossing.surgery_exterior
#print axioms Morse.Crossing.surgery_insert

#print axioms Spin.extends_iff_period
#print axioms Spin.parity_connected_sum
#print axioms Spin.parity_homologous

#print axioms Morse.Normal.birth
#print axioms Morse.Normal.death

#print axioms Meridian.marked_trace
#print axioms Meridian.Trace.exterior_connected
#print axioms Meridian.Trace.Marked.route

#print axioms Morse.collared_band

#print axioms Curve.Tube.no_jump
#print axioms Curve.Tube.not_regular
#print axioms Curve.Tube.distinct_matching

#print axioms changeParam_carrier
#print axioms Meridian.Trace.State.finish_changed
#print axioms Meridian.Trace.Family.resolve_either
#print axioms Meridian.Trace.Family.slice_changed

#print axioms Curve.Tube.path

#print axioms Param.fill_inj
#print axioms Param.fill_reg
#print axioms Param.collar
#print axioms Param.anchor

#print axioms FibreBody.Height.center_exists
#print axioms FibreBody.Height.Center.low
#print axioms FibreBody.Height.Profile.exists_profile

#print axioms Meridian.Trace.ends
#print axioms Meridian.Connect.generic_arc
#print axioms Meridian.Connect.smooth_arc
#print axioms Meridian.Trace.Ends.arc
#print axioms Meridian.Trace.Ends.Arc.relative

#print axioms Param.level_deriv
#print axioms Param.uniform
#print axioms Param.Anchored.straight

#print axioms Curve.moves_of_joined
#print axioms Curve.Tube.choose_exit
#print axioms Curve.Tube.Exit.regular_tail
#print axioms Curve.Tube.Exit.strict

#print axioms FibreBody.Height.Strip.exists_strip
#print axioms FibreBody.Height.Strip.inj
#print axioms FibreBody.Height.Strip.image
#print axioms FibreBody.Height.Strip.rim

#print axioms FibreBody.Height.single_ball

#print axioms Curve.Tube.extend
#print axioms Curve.Tube.join
#print axioms Curve.Tube.arc

#print axioms Morse.Normal.lower
#print axioms Morse.Normal.raise
#print axioms FibreBody.Height.retune

#print axioms Param.Anchored.pointed
#print axioms Param.Deform.separate
#print axioms Param.Anchored.isotopy

#print axioms Param.Shell.regular_glued
#print axioms Param.Shell.unique
#print axioms Param.prescribed
#print axioms Meridian.Trace.Family.slice

#print axioms Curve.Slit.stable_arc
#print axioms Curve.Slit.bypass
#print axioms Curve.Tube.paired_or_flip

#print axioms Meridian.Connect.relative_frame
#print axioms Meridian.Connect.splice
#print axioms Meridian.Trace.Ends.Arc.chart
#print axioms Meridian.Trace.Ends.Arc.tube

#print axioms Curve.Tube.aligned_or_flip

#print axioms Curve.Tube.Transverse.crosses
#print axioms Curve.Tube.Transverse.push
#print axioms Morse.Passage.back_end
#print axioms Morse.Stage.beltCurve_smooth
#print axioms Morse.Stage.attachCurve_smooth

#print axioms Meridian.Connect.paste_chart
#print axioms Meridian.Trace.Ends.Arc.Tube.straight
#print axioms Meridian.Trace.Ends.Arc.Tube.prepare

#print axioms Curve.Tube.first_bridge
#print axioms Curve.Tube.second_bridge
#print axioms Curve.Tube.arc_disjoint

#print axioms LevelFrame.Block.jac_ne
#print axioms LevelFrame.Block.sign
#print axioms LevelFrame.Block.change_jac
#print axioms LevelFrame.Block.orientation

#print axioms Morse.EndShift.strip
#print axioms FibreBody.Height.plane_collar
#print axioms Meridian.Trace.State.Sheet.level_orientation

#print axioms Curve.rotate_smooth
#print axioms Curve.Tube.family_smooth
#print axioms Curve.Tube.family_inverse_smooth
#print axioms Curve.Tube.twist_dehn

#print axioms Morse.Drop.exists_drop
#print axioms Morse.Direction.of_regular
#print axioms Morse.Mask.revalue
#print axioms Morse.Mask.glue
#print axioms Morse.Trivialization.bridge

#print axioms Morse.quadratic
#print axioms Morse.Normal.converse
#print axioms Morse.critical_pull
#print axioms Morse.Normal.push

#print axioms Morse.Normal.routing
#print axioms Morse.Normal.lower_across
#print axioms Morse.Normal.pass_lower

#print axioms Meridian.Connect.Neck.replacement_regular
#print axioms Meridian.Connect.Neck.bridge_connected
#print axioms Meridian.Trace.Ends.Arc.Tube.change
#print axioms Meridian.Trace.Ends.Arc.Tube.Change.block_connected
#print axioms Meridian.Trace.Ends.Arc.Tube.Change.regular

#print axioms Meridian.Connect.drop
#print axioms Meridian.Trace.Modification.restore_marked
#print axioms Meridian.Trace.step
#print axioms Meridian.Trace.Marked.connect
#print axioms Meridian.connected_trace_of_smooth
#print axioms Meridian.connected_trace
#print axioms Meridian.Trace.connected_family
#print axioms FibreBody.Blocked.step
#print axioms FibreBody.Blocked.nontrivial
#print axioms FibreBody.blocked_of_not_slice

#print axioms Morse.Normal.reflected
#print axioms Morse.Revalue.unreflect
#print axioms Morse.Normal.pass_raise
#print axioms Morse.Swap.adjacent

#print axioms FibreBody.Site.cases_result
#print axioms FibreBody.Site.Edit.smooth_f
#print axioms FibreBody.Site.Edit.transfer_normal
#print axioms FibreBody.Site.Edit.points_eq
#print axioms FibreBody.Site.Edit.install
#print axioms FibreBody.Site.Edit.Valid.height

#print axioms FibreBody.Height.sort_step
#print axioms FibreBody.Height.sort
#print axioms FibreBody.Height.ordered

#print axioms Curve.Orientation.standard
#print axioms Curve.Axis.exists_axis
#print axioms Curve.Axis.splice
#print axioms Curve.Axis.ends
#print axioms Curve.Tube.Bridge.ribbon

#print axioms Morse.Passage.exists_passage
#print axioms Morse.Passage.trans_e
#print axioms Morse.Passage.twisted
#print axioms Morse.Passage.twist_e

#print axioms FibreBody.Height.window
#print axioms NormalForm.product_local
#print axioms Spin.split_apply
#print axioms FibreBody.Height.Horizontal.embedding
#print axioms FibreBody.Height.Horizontal.site
#print axioms FibreBody.Height.Horizontal.clear

#print axioms Curve.Tube.Ribbon.collar
#print axioms Curve.Strips.annulus
#print axioms Curve.Tube.Ready.wrap
#print axioms Curve.Tube.Wrap.fibre
#print axioms Curve.Tube.Wrap.inter
#print axioms Curve.Tube.Wrap.transverse

#print axioms FibreBody.Site.connected
#print axioms Spin.turn_flip
#print axioms FibreBody.Height.Horizontal.no_added
#print axioms FibreBody.Height.Horizontal.twisted_transfer
#print axioms FibreBody.Height.Horizontal.twisted_count
#print axioms FibreBody.Height.Horizontal.twisted_label
#print axioms FibreBody.Height.Horizontal.twisted_sorted

#print axioms Morse.Replacement.critical
#print axioms FibreBody.Height.remove_pair
#print axioms Morse.EndShift.prescribe
#print axioms Morse.Stage.top_shift
#print axioms Morse.Stage.bottom_shift
#print axioms Morse.Stage.start_chart
#print axioms Morse.Stage.finish_chart

#print axioms FibreBody.Height.Round.radius_smooth
#print axioms FibreBody.Height.Round.radial
#print axioms FibreBody.Height.Round.rotate_dv
#print axioms FibreBody.Height.Horizontal.candidates
#print axioms FibreBody.Height.Horizontal.lower_value
#print axioms FibreBody.Height.Horizontal.upper_value

#print axioms Morse.Merge.contact
#print axioms Morse.Merge.Sides.index_one
#print axioms Morse.Merge.Contact.once
#print axioms Morse.Merge.Contact.lower
#print axioms Morse.Merge.lower_past

#print axioms Curve.Tube.perturb_upper
#print axioms Curve.Tube.perturb_hit
#print axioms Curve.Tube.Wrap.core_pieces
#print axioms Curve.Tube.Wrap.turn_pieces
#print axioms Curve.Tube.Layout.realize

#print axioms FibreBody.Height.Window.move_inj
#print axioms FibreBody.Height.Window.move_local
#print axioms FibreBody.Height.Window.move_open
#print axioms FibreBody.Height.Window.move_full

#print axioms FibreBody.Height.Round.axis_local
#print axioms FibreBody.Height.Round.coord_local
#print axioms FibreBody.Height.Horizontal.lower_normal
#print axioms FibreBody.Height.Horizontal.upper_normal
#print axioms FibreBody.Height.Horizontal.round_added
#print axioms FibreBody.Height.Horizontal.round_valid
#print axioms FibreBody.Height.Horizontal.round_points

#print axioms Curve.Tube.Transverse.symm
#print axioms Curve.Tube.reduce
#print axioms Curve.Tube.reduce_disjoint

#print axioms Morse.Cancellation.Window.make
#print axioms Morse.Cancellation.Panel.replace
#print axioms Morse.Cancellation.ProductPanel.replace
#print axioms Morse.Stage.panel
#print axioms Morse.Stage.high_panel

#print axioms Morse.Merge.Ready.adjacent
#print axioms Morse.Stage.Consecutive.passage
#print axioms Morse.Normal.small_stage
#print axioms Morse.Merge.View.pair
#print axioms Morse.Merge.Pair.decrease
#print axioms FibreBody.Height.Label.reduced_or_pair
#print axioms FibreBody.Height.Minimal.reduced
#print axioms FibreBody.Height.minimal_ordered

#print axioms Morse.Track.read_smooth
#print axioms Morse.Track.face
#print axioms Morse.Passage.go_local
#print axioms Morse.Track.change_smooth
#print axioms Morse.Track.compare
#print axioms Morse.Track.passage

#print axioms Curve.Tube.separates_sphere
#print axioms FibreBody.Height.Reduced.lower
#print axioms FibreBody.Height.Reduced.upper_level
#print axioms FibreBody.Height.Reduced.nonseparating
#print axioms FibreBody.Height.Reduced.adjacent
#print axioms FibreBody.Height.Reduced.stages

#print axioms Morse.Cancellation.tangent_out
#print axioms Morse.Cancellation.tangent_decrease
#print axioms Morse.Stage.caps_of_once
#print axioms Morse.Stage.Caps.angular

#print axioms Twisted.profile_valid
#print axioms Twisted.factor_high
#print axioms Twisted.correction_smooth
#print axioms Twisted.incoming_flip

#print axioms FibreBody.Height.Horizontal.travel_inj
#print axioms FibreBody.Height.Horizontal.travel_full
#print axioms FibreBody.Height.Horizontal.downward_dehn
#print axioms FibreBody.Height.Horizontal.twisted_motion

#print axioms Morse.Band.critical
#print axioms Morse.Band.of_map
#print axioms Morse.Band.track
#print axioms Morse.Band.stage
#print axioms Morse.Stage.waist_time
#print axioms Morse.Stage.foot_time
#print axioms Morse.Across.trans
#print axioms Morse.Track.across
#print axioms Morse.Across.move

#print axioms Morse.Cancellation.Window.under_slope
#print axioms Morse.Stage.minimum_home
#print axioms Morse.Stage.low_panel

#print axioms FibreBody.Height.remove_pair_eq
#print axioms Morse.Stage.cancel01
#print axioms Morse.Stage.Consecutive.cancel01

#print axioms Curve.Tube.Transverse.congr
#print axioms Curve.Tube.Transverse.finite
#print axioms Morse.Passage.perturb
#print axioms Curve.Tube.Transverse.nonseparating

#print axioms Morse.Meeting.cancel
#print axioms Curve.Tube.push_count
#print axioms Curve.Tube.push_free
#print axioms FibreBody.Height.Peak.inside
#print axioms FibreBody.Height.minimal_peak

#print axioms FibreBody.Height.Horizontal.roundBand
#print axioms FibreBody.Height.Horizontal.roundBand_far
#print axioms FibreBody.Height.Horizontal.roundBand_pole
#print axioms Morse.Track.scale

#print axioms FibreBody.Height.Lower.move
#print axioms FibreBody.Height.Upper.move
#print axioms FibreBody.Height.Peak.move
#print axioms FibreBody.Height.Peak.erase
#print axioms FibreBody.Height.Peak.erase_above

#print axioms Morse.Cancellation.Stripe.inverse_axes
#print axioms Morse.Cancellation.Stripe.Radius.square_smooth

#print axioms Curve.Tube.Dehn.interpolate
#print axioms FibreBody.Height.Horizontal.twistedBand
#print axioms FibreBody.Height.Horizontal.twist_across
#print axioms FibreBody.Height.Peak.window
#print axioms FibreBody.Height.Peak.reduce
#print axioms FibreBody.Height.Peak.Reduction.below
#print axioms FibreBody.Height.Peak.Reduction.above
#print axioms FibreBody.Height.Peak.Reduction.twisted_peak

#print axioms FibreBody.Height.Horizontal.upper_stage
#print axioms FibreBody.Height.Horizontal.lower_stage
#print axioms FibreBody.Height.Horizontal.round_count_le
#print axioms FibreBody.Height.Horizontal.round_below
#print axioms FibreBody.Height.Horizontal.round_above
#print axioms FibreBody.Height.Horizontal.round_lower
#print axioms FibreBody.Height.Horizontal.round_upper

#print axioms FibreBody.Height.Peak.Reduction.round_peaks
#print axioms FibreBody.Height.Peak.Reduction.round_peak
#print axioms FibreBody.Height.Obstruction.least
#print axioms FibreBody.Height.Obstruction.Least.impossible
#print axioms FibreBody.Height.resolve

#print axioms Morse.Cancellation.Stripe.joint_exists
#print axioms Morse.Cancellation.Stripe.Joint.bearing
#print axioms Morse.Cancellation.Span.make
#print axioms Morse.Cancellation.Span.band_smooth
#print axioms Morse.Cancellation.Span.band_range
#print axioms Morse.Cancellation.Span.band_time
#print axioms Morse.Cancellation.Span.band_x
#print axioms Morse.Cancellation.Span.band_v

#print axioms Morse.Cancellation.Saddle.model_range
#print axioms Morse.Cancellation.Saddle.model_smooth
#print axioms Morse.Cancellation.Saddle.model_slope
#print axioms Morse.Stage.saddle_start
#print axioms Morse.Stage.saddle_end
#print axioms Morse.Cancellation.Stripe.Joint.band_slope
#print axioms Morse.Cancellation.Stripe.Joint.band_panel
#print axioms Morse.Stage.pair_panel

#print axioms Morse.Stage.pair_start
#print axioms Morse.Stage.pair_end
#print axioms Morse.Stage.cancel12
#print axioms Morse.Stage.Consecutive.cancel12
