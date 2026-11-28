import PRA.AffineEvolutionDerivatives
import PRA.AffineEvolutionSeries
import PRA.AffineFixedPointAnalytic
import PRA.AffinePauliOde
import PRA.AmplificationAssociativity
import PRA.AmplifiedInputMap
import PRA.AmplifiedTraceMap
import PRA.AnalyticCoefficients
import PRA.AveragedGaussianRisk
import PRA.BackwardVolterraEvolution
import PRA.BatchGaussianPosterior
import PRA.BatchInformationAlgebra
import PRA.BellEffectFunctional
import PRA.BernoulliMGF
import PRA.BinomialHoeffding
import PRA.BinomialMGF
import PRA.BinomialPower
import PRA.BlockAmplification
import PRA.BlockCompression
import PRA.BlockGaussianFamily
import PRA.BlockOperatorNorm
import PRA.BornDerivativeBridge
import PRA.BornTaylor
import PRA.CanonicalGaussianRisk
import PRA.CCZBlind
import PRA.CCZBorn
import PRA.CCZChoi
import PRA.CenteredChoiLoss
import PRA.ChoiChannel
import PRA.ChoiCoordinates
import PRA.ChoiDerivativeBridge
import PRA.ChoiTangentDimension
import PRA.ClippedPartitionData
import PRA.ClosedStep
import PRA.CompletePositivity
import PRA.ComplexEffectHalf
import PRA.ComplexTraceContraction
import PRA.ConfidenceEvents
import PRA.ConstructedEvolutionUniqueness
import PRA.ConstructedPropagator
import PRA.CPTPTraceContraction
import PRA.CStarEffectBound
import PRA.CumulativeBudget
import PRA.CurvatureSupport
import PRA.CutoffIntegralContinuity
import PRA.DiagnosticGaussianModel
import PRA.DiamondAlgebra
import PRA.DiamondLinear
import PRA.DiamondSupremum
import PRA.DilationTraceNorm
import PRA.DirectionalBudget
import PRA.DirectionalJetLink
import PRA.DirectionBudget
import PRA.DuhamelIdentity
import PRA.DuhamelParameterDerivative
import PRA.FiniteAmbiguity
import PRA.FiniteAmbiguityMaximum
import PRA.FiniteCountBudgetWitness
import PRA.FiniteCountDecimals
import PRA.FiniteCountModelWitness
import PRA.FiniteCountPower
import PRA.FiniteCountWitness
import PRA.FiniteGaussianRisk
import PRA.FiniteHamiltonianAssembly
import PRA.FiniteOdeSmoothBudget
import PRA.FiniteProjectionExt
import PRA.FiniteStep
import PRA.FiniteTripleProductBudget
import PRA.FixedHamiltonianPulse
import PRA.FixedPulseBornRemainder
import PRA.FixedPulseDerivativeGeometry
import PRA.FixedPulseDerivativeHalf
import PRA.FixedPulseObservableBudgets
import PRA.FixedPulsePairedRemainder
import PRA.FixedPulseQuantumBudget
import PRA.FixedPulseUniqueness
import PRA.FixedTimePartition
import PRA.FullInsertionBudget
import PRA.GaussianBlockConditioning
import PRA.GaussianBlockIndependence
import PRA.GaussianCandidateMeasurement
import PRA.GaussianConcatenation
import PRA.GaussianControlRisk
import PRA.GaussianCoordinateSchur
import PRA.GaussianCovarianceRisk
import PRA.GaussianDesignConsequences
import PRA.GaussianDiagonalBlocks
import PRA.GaussianDirectionModel
import PRA.GaussianDirectionSplit
import PRA.GaussianFiniteSum
import PRA.GaussianGainInformation
import PRA.GaussianIndependentSum
import PRA.GaussianKernelRisk
import PRA.GaussianLinearImage
import PRA.GaussianMarginalInformation
import PRA.GaussianMatrixUpdates
import PRA.GaussianMoments
import PRA.GaussianMultivariateRisk
import PRA.GaussianOrthogonalInformation
import PRA.GaussianOverlap
import PRA.GaussianPosterior
import PRA.GaussianQuadraticRisk
import PRA.GaussianRegressionAlgebra
import PRA.GaussianRegressionLaw
import PRA.GaussianRisk
import PRA.GaussianRiskLaw
import PRA.GaussianTranslation
import PRA.GaussianWhitening
import PRA.Geometry
import PRA.HamiltonianBudgetIntegrability
import PRA.HamiltonianBudgetRegularity
import PRA.HamiltonianDirections
import PRA.HamiltonianLift
import PRA.HamiltonianQuantumMap
import PRA.HermitianDilation
import PRA.HermitianDimension
import PRA.HermitianTraceNorm
import PRA.HigherTaylor
import PRA.HilbertLoss
import PRA.IdentityVolterraBudget
import PRA.IndependentShiftConditioning
import PRA.InformationDimension
import PRA.InsertionChain
import PRA.LinearFunctionalDerivative
import PRA.LinearInformation
import PRA.LinearOdeIteratedDeriv
import PRA.LogarithmChartMetric
import PRA.LossDerivativeBridge
import PRA.MainPropositions
import PRA.MatrixDerivativeGeometry
import PRA.MatrixEffectTraceBound
import PRA.MatrixHilbert
import PRA.MatrixIntervalGeometry
import PRA.MatrixJordan
import PRA.MatrixTraceDual
import PRA.MatrixTraceMultiplication
import PRA.MixedBudgetProduct
import PRA.MixedDerivativeLineLink
import PRA.NonlinearHiddenWitness
import PRA.NormalizedBellInput
import PRA.ObservationBound
import PRA.ObservationFromBudgets
import PRA.ObservationFromFixedPulses
import PRA.OrderedInformation
import PRA.PairedDerivative
import PRA.PairedIntegralRemainder
import PRA.PairedTaylor
import PRA.PauliBorn
import PRA.PauliChannelBridge
import PRA.PauliCurveBudget
import PRA.PauliDirectionBudget
import PRA.PauliModel
import PRA.PenroseProjection
import PRA.PhysicalInsertionBound
import PRA.PiecewiseBudgetProduct
import PRA.PiecewiseChoiBudget
import PRA.PiecewiseCoefficientIntegrability
import PRA.PiecewiseEvolutionDerivatives
import PRA.PiecewiseObservableBudgets
import PRA.PiecewiseQuantumBudget
import PRA.ProductDerivativeBudget
import PRA.QuadraticCertificate
import PRA.QuantumDerivativeBudget
import PRA.QuantumVolterraBudget
import PRA.QubitChoi
import PRA.RankOneDerivative
import PRA.RankOneMetric
import PRA.ResponseCoordinates
import PRA.ScalarBounds
import PRA.ScalarJet
import PRA.ScalarVolterraFamily
import PRA.SequentialBatchPosterior
import PRA.SmoothWitness
import PRA.SVDResponse
import PRA.TaylorCertificate
import PRA.ThreePulseBudget
import PRA.ThresholdGain
import PRA.ThresholdInverse
import PRA.ThresholdOptimal
import PRA.ToyAssembly
import PRA.ToyChannelIdentity
import PRA.ToyCoefficients
import PRA.ToyDerivatives
import PRA.ToyDirectionScaling
import PRA.ToyFourthBudget
import PRA.ToyPairedCompletion
import PRA.ToySmoothness
import PRA.ToyZEffect
import PRA.ToyZPartialIdentity
import PRA.TraceIntegral
import PRA.TraceOperatorNorm
import PRA.TrigonometricRotation
import PRA.TrigonometricTaylor
import PRA.TrigonometricWitness
import PRA.TrustRegionCertificate
import PRA.TrustRegionCurvature
import PRA.TrustRegionExistence
import PRA.TrustRegionStationarity
import PRA.TwoPointRisk
import PRA.UnitaryChoiMetric
import PRA.UnitaryConjugation
import PRA.UnitaryTangentCurve
import PRA.UnitaryTargetEffect
import PRA.VolterraEvolutionAnalytic
import PRA.VolterraEvolutionConstruction
import PRA.VolterraFactorialIdentity
import PRA.VolterraHigherDerivatives
import PRA.VolterraInsertionGeometry
import PRA.VolterraInverseIdentity
import PRA.VolterraKernel
import PRA.VolterraNaturality
import PRA.VolterraOperator
import PRA.VolterraParameterMap
import PRA.VolterraPiecewiseModel
import PRA.VolterraPowerBudget
import PRA.VolterraSharpBudget
import PRA.VolterraShiftedDerivative
import PRA.VolterraSymmetry
import PRA.VolterraTimeDerivative

/- Every paper-project theorem must have only the standard logical dependencies. -/
#check PRA.affine_resolvent_hasFPowerSeries
#print axioms PRA.affine_resolvent_hasFPowerSeries
#check PRA.affine_fixed_point_hasFPowerSeriesAt
#print axioms PRA.affine_fixed_point_hasFPowerSeriesAt
#check PRA.affine_fixed_point_iteratedFDeriv
#print axioms PRA.affine_fixed_point_iteratedFDeriv
#check PRA.affine_evolution_series_apply
#print axioms PRA.affine_evolution_series_apply
#check PRA.affine_evolution_series_norm_bound
#print axioms PRA.affine_evolution_series_norm_bound
#check PRA.affine_evolution_radius_positive
#print axioms PRA.affine_evolution_radius_positive
#check PRA.affine_evolution_series_radius
#print axioms PRA.affine_evolution_series_radius
#check PRA.affine_fixed_point_resolvent
#print axioms PRA.affine_fixed_point_resolvent
#check PRA.affine_fixed_point_analyticAt
#print axioms PRA.affine_fixed_point_analyticAt
#check PRA.affine_pauli_rotation_ode
#print axioms PRA.affine_pauli_rotation_ode
#check PRA.affine_pauli_channel_ode
#print axioms PRA.affine_pauli_channel_ode
#check PRA.amplification_associativity
#print axioms PRA.amplification_associativity
#check PRA.amplification_two_positive
#print axioms PRA.amplification_two_positive
#check PRA.completely_positive_complex_amplified_contraction
#print axioms PRA.completely_positive_complex_amplified_contraction
#check PRA.amplified_input_product
#print axioms PRA.amplified_input_product
#check PRA.amplified_trace_map_mul
#print axioms PRA.amplified_trace_map_mul
#check PRA.amplified_trace_map_norm
#print axioms PRA.amplified_trace_map_norm
#check PRA.amplified_trace_map_channel_bound
#print axioms PRA.amplified_trace_map_channel_bound
#check PRA.paired_derivative_coefficients_eval
#print axioms PRA.paired_derivative_coefficients_eval
#check PRA.paired_analytic_remainder
#print axioms PRA.paired_analytic_remainder
#check PRA.scaled_whitener_covariance
#print axioms PRA.scaled_whitener_covariance
#check PRA.scaled_whitener_unit
#print axioms PRA.scaled_whitener_unit
#check PRA.euclidean_matrix_map_smul
#print axioms PRA.euclidean_matrix_map_smul
#check PRA.averaged_gaussian_worst_risk_lower_bound
#print axioms PRA.averaged_gaussian_worst_risk_lower_bound
#check PRA.backward_volterra_coefficient_integrable
#print axioms PRA.backward_volterra_coefficient_integrable
#check PRA.backward_volterra_coefficient_continuousAt
#print axioms PRA.backward_volterra_coefficient_continuousAt
#check PRA.backward_volterra_initial
#print axioms PRA.backward_volterra_initial
#check PRA.backward_volterra_piecewise_time_derivative
#print axioms PRA.backward_volterra_piecewise_time_derivative
#check PRA.batch_precision_posdef
#print axioms PRA.batch_precision_posdef
#check PRA.independent_batch_gaussian_posterior
#print axioms PRA.independent_batch_gaussian_posterior
#check PRA.block_diagonal_stacked_mul
#print axioms PRA.block_diagonal_stacked_mul
#check PRA.block_diagonal_stacked_mulVec
#print axioms PRA.block_diagonal_stacked_mulVec
#check PRA.stacked_transpose_mulVec
#print axioms PRA.stacked_transpose_mulVec
#check PRA.block_diagonal_posdef
#print axioms PRA.block_diagonal_posdef
#check PRA.block_diagonal_inverse
#print axioms PRA.block_diagonal_inverse
#check PRA.stacked_information_precision
#print axioms PRA.stacked_information_precision
#check PRA.stacked_information_vector
#print axioms PRA.stacked_information_vector
#check PRA.trace_image_effect_matrix
#print axioms PRA.trace_image_effect_matrix
#check PRA.trace_image_effect_norm
#print axioms PRA.trace_image_effect_norm
#check PRA.qubit_bell_vector_norm
#print axioms PRA.qubit_bell_vector_norm
#check PRA.qubit_bell_effect_norm
#print axioms PRA.qubit_bell_effect_norm
#check PRA.qubit_bell_effect_channel
#print axioms PRA.qubit_bell_effect_channel
#check PRA.qubit_bell_z_effect_norm
#print axioms PRA.qubit_bell_z_effect_norm
#check PRA.bernoulli_partition_pos
#print axioms PRA.bernoulli_partition_pos
#check PRA.bernoulli_gap_derivative
#print axioms PRA.bernoulli_gap_derivative
#check PRA.bernoulli_gap_second_derivative
#print axioms PRA.bernoulli_gap_second_derivative
#check PRA.bernoulli_gap_curvature_nonneg
#print axioms PRA.bernoulli_gap_curvature_nonneg
#check PRA.bernoulli_gap_nonneg
#print axioms PRA.bernoulli_gap_nonneg
#check PRA.bernoulli_centered_mgf_bound
#print axioms PRA.bernoulli_centered_mgf_bound
#check PRA.binomial_two_sided_tail
#print axioms PRA.binomial_two_sided_tail
#check PRA.hoeffding_tail_at_width
#print axioms PRA.hoeffding_tail_at_width
#check PRA.binomial_hoeffding_coverage
#print axioms PRA.binomial_hoeffding_coverage
#check PRA.binomial_mass_real
#print axioms PRA.binomial_mass_real
#check PRA.binomial_centered_mgf_exact
#print axioms PRA.binomial_centered_mgf_exact
#check PRA.binomial_centered_subgaussian
#print axioms PRA.binomial_centered_subgaussian
#check PRA.subgaussian_neg
#print axioms PRA.subgaussian_neg
#check PRA.binomial_positive_margin_failure
#print axioms PRA.binomial_positive_margin_failure
#check PRA.binomial_nonzero_step_failure
#print axioms PRA.binomial_nonzero_step_failure
#check PRA.block_amplification_as_reindex
#print axioms PRA.block_amplification_as_reindex
#check PRA.block_amplification_positive
#print axioms PRA.block_amplification_positive
#check PRA.block_amplification_trace_preserving
#print axioms PRA.block_amplification_trace_preserving
#check PRA.sum_injection_left_action
#print axioms PRA.sum_injection_left_action
#check PRA.sum_injection_right_action
#print axioms PRA.sum_injection_right_action
#check PRA.sum_injection_left_norm_le
#print axioms PRA.sum_injection_left_norm_le
#check PRA.sum_injection_right_norm_le
#print axioms PRA.sum_injection_right_norm_le
#check PRA.block_upper_right_compression
#print axioms PRA.block_upper_right_compression
#check PRA.block_upper_right_norm_le
#print axioms PRA.block_upper_right_norm_le
#check PRA.block_lower_left_norm_le
#print axioms PRA.block_lower_left_norm_le
#check PRA.block_diagonal_quadratic
#print axioms PRA.block_diagonal_quadratic
#check PRA.independent_gaussian_block_family
#print axioms PRA.independent_gaussian_block_family
#check PRA.euclidean_sum_norm_sq
#print axioms PRA.euclidean_sum_norm_sq
#check PRA.euclidean_sum_elim_norm_sq
#print axioms PRA.euclidean_sum_elim_norm_sq
#check PRA.matrix_operator_norm_le_of_action
#print axioms PRA.matrix_operator_norm_le_of_action
#check PRA.block_diagonal_operator_norm_le
#print axioms PRA.block_diagonal_operator_norm_le
#check PRA.singleton_compression_trace
#print axioms PRA.singleton_compression_trace
#check PRA.channel_cp_positive
#print axioms PRA.channel_cp_positive
#check PRA.unamplified_normalized_state_trace_bound
#print axioms PRA.unamplified_normalized_state_trace_bound
#check PRA.channel_born_iterated_derivative_half
#print axioms PRA.channel_born_iterated_derivative_half
#check PRA.iterated_deriv_single_jet
#print axioms PRA.iterated_deriv_single_jet
#check PRA.probability_analytic_remainder
#print axioms PRA.probability_analytic_remainder
#check PRA.covariance_root_unit
#print axioms PRA.covariance_root_unit
#check PRA.covariance_root_whitening_unit
#print axioms PRA.covariance_root_whitening_unit
#check PRA.covariance_root_whitens
#print axioms PRA.covariance_root_whitens
#check PRA.canonical_finite_diagnostic_risk
#print axioms PRA.canonical_finite_diagnostic_risk
#check PRA.first_phase_product
#print axioms PRA.first_phase_product
#check PRA.same_first_bit_channel_entry
#print axioms PRA.same_first_bit_channel_entry
#check PRA.ccz_block_evolution
#print axioms PRA.ccz_block_evolution
#check PRA.ccz_repeated_block_evolution
#print axioms PRA.ccz_repeated_block_evolution
#check PRA.ccz_repeated_diagnosis_blind
#print axioms PRA.ccz_repeated_diagnosis_blind
#check PRA.ccz_channel_entry
#print axioms PRA.ccz_channel_entry
#check PRA.ccz_supplemental_born_probability
#print axioms PRA.ccz_supplemental_born_probability
#check PRA.ccz_error_exponential
#print axioms PRA.ccz_error_exponential
#check PRA.ccz_relative_traces
#print axioms PRA.ccz_relative_traces
#check PRA.ccz_dephased_target_loss
#print axioms PRA.ccz_dephased_target_loss
#check PRA.pure_matrix_frobenius_norm_one
#print axioms PRA.pure_matrix_frobenius_norm_one
#check PRA.centered_choi_trace_bound
#print axioms PRA.centered_choi_trace_bound
#check PRA.centered_choi_loss_difference
#print axioms PRA.centered_choi_loss_difference
#check PRA.unitary_channel_choi
#print axioms PRA.unitary_channel_choi
#check PRA.choi_channel_linear_combination
#print axioms PRA.choi_channel_linear_combination
#check PRA.unitary_choi_overlap
#print axioms PRA.unitary_choi_overlap
#check PRA.choi_tangent_embedding_injective
#print axioms PRA.choi_tangent_embedding_injective
#check PRA.choi_tangent_image_dimension
#print axioms PRA.choi_tangent_image_dimension
#check PRA.choi_tangent_image_membership
#print axioms PRA.choi_tangent_image_membership
#check PRA.choi_coordinates_frobenius_norm
#print axioms PRA.choi_coordinates_frobenius_norm
#check PRA.choi_basis_matrix_hermitian
#print axioms PRA.choi_basis_matrix_hermitian
#check PRA.choi_coordinate_trace_formula
#print axioms PRA.choi_coordinate_trace_formula
#check PRA.normalized_choi_cptp_psd
#print axioms PRA.normalized_choi_cptp_psd
#check PRA.normalized_choi_tp_trace
#print axioms PRA.normalized_choi_tp_trace
#check PRA.normalized_choi_iterated_derivative
#print axioms PRA.normalized_choi_iterated_derivative
#check PRA.normalized_choi_iterated_derivative_trace_bound
#print axioms PRA.normalized_choi_iterated_derivative_trace_bound
#check PRA.channel_effect_iterated_derivative_half
#print axioms PRA.channel_effect_iterated_derivative_half
#check PRA.matrix_partial_trace_star
#print axioms PRA.matrix_partial_trace_star
#check PRA.matrix_trace_section_star
#print axioms PRA.matrix_trace_section_star
#check PRA.partial_trace_section_identity
#print axioms PRA.partial_trace_section_identity
#check PRA.hermitian_partial_trace_surjective
#print axioms PRA.hermitian_partial_trace_surjective
#check PRA.choi_tangent_real_dimension
#print axioms PRA.choi_tangent_real_dimension
#check PRA.finite_partition_extension_monotone
#print axioms PRA.finite_partition_extension_monotone
#check PRA.finite_partition_extension_endpoints
#print axioms PRA.finite_partition_extension_endpoints
#check PRA.clipped_time_grid_inputs
#print axioms PRA.clipped_time_grid_inputs
#check PRA.clipped_piece_subset
#print axioms PRA.clipped_piece_subset
#check PRA.stationaryStep_properties
#print axioms PRA.stationaryStep_properties
#check PRA.clipped_stationaryStep_minimizes
#print axioms PRA.clipped_stationaryStep_minimizes
#check PRA.amplification_ancilla_reindex
#print axioms PRA.amplification_ancilla_reindex
#check PRA.channel_cp_amplification_positive
#print axioms PRA.channel_cp_amplification_positive
#check PRA.channel_cp_complex_trace_contraction
#print axioms PRA.channel_cp_complex_trace_contraction
#check PRA.trace_image_operator_norm_le
#print axioms PRA.trace_image_operator_norm_le
#check PRA.channel_cp_amplified_norm_le
#print axioms PRA.channel_cp_amplified_norm_le
#check PRA.matrix_traceless_effect_half_complex
#print axioms PRA.matrix_traceless_effect_half_complex
#check PRA.two_positive_star_preserving
#print axioms PRA.two_positive_star_preserving
#check PRA.block_amplification_dilation
#print axioms PRA.block_amplification_dilation
#check PRA.two_positive_trace_preserving_complex_contraction
#print axioms PRA.two_positive_trace_preserving_complex_contraction
#check PRA.simultaneous_coverage_failure_bound
#print axioms PRA.simultaneous_coverage_failure_bound
#check PRA.joint_risk_from_simultaneous_intervals
#print axioms PRA.joint_risk_from_simultaneous_intervals
#check PRA.constructed_evolution_unique
#print axioms PRA.constructed_evolution_unique
#check PRA.constructed_propagator_reference
#print axioms PRA.constructed_propagator_reference
#check PRA.constructed_propagator_backward_derivative
#print axioms PRA.constructed_propagator_backward_derivative
#check PRA.constructed_propagator_diagonal
#print axioms PRA.constructed_propagator_diagonal
#check PRA.positive_trace_preserving_contraction
#print axioms PRA.positive_trace_preserving_contraction
#check PRA.positive_map_hermiticity
#print axioms PRA.positive_map_hermiticity
#check PRA.amplification_trace_preserving
#print axioms PRA.amplification_trace_preserving
#check PRA.completely_positive_amplified_contraction
#print axioms PRA.completely_positive_amplified_contraction
#check PRA.selfadjoint_norm_of_order_interval
#print axioms PRA.selfadjoint_norm_of_order_interval
#check PRA.effect_center_operator_norm
#print axioms PRA.effect_center_operator_norm
#check PRA.traceless_functional_effect_half
#print axioms PRA.traceless_functional_effect_half
#check PRA.positive_unital_selfadjoint_contraction
#print axioms PRA.positive_unital_selfadjoint_contraction
#check PRA.cumulative_budget_zero
#print axioms PRA.cumulative_budget_zero
#check PRA.cumulative_budget_continuousOn
#print axioms PRA.cumulative_budget_continuousOn
#check PRA.cumulative_budget_nonneg
#print axioms PRA.cumulative_budget_nonneg
#check PRA.cumulative_budget_hasDerivAt
#print axioms PRA.cumulative_budget_hasDerivAt
#check PRA.cumulative_budget_smul
#print axioms PRA.cumulative_budget_smul
#check PRA.three_block_quadratic_upper
#print axioms PRA.three_block_quadratic_upper
#check PRA.three_block_ball_upper
#print axioms PRA.three_block_ball_upper
#check PRA.three_block_ball_attains
#print axioms PRA.three_block_ball_attains
#check PRA.toy_curvature_signs
#print axioms PRA.toy_curvature_signs
#check PRA.continuousAt_cutoff_integral
#print axioms PRA.continuousAt_cutoff_integral
#check PRA.continuous_cutoff_integral
#print axioms PRA.continuous_cutoff_integral
#check PRA.diagnostic_observation_gaussian
#print axioms PRA.diagnostic_observation_gaussian
#check PRA.deterministic_control_risk
#print axioms PRA.deterministic_control_risk
#check PRA.finite_diagnostic_model_control_risk
#print axioms PRA.finite_diagnostic_model_control_risk
#check PRA.full_diamond_action_bound
#print axioms PRA.full_diamond_action_bound
#check PRA.amplification_comp
#print axioms PRA.amplification_comp
#check PRA.trace_image_operator_comp
#print axioms PRA.trace_image_operator_comp
#check PRA.amplified_trace_norm_comp_le
#print axioms PRA.amplified_trace_norm_comp_le
#check PRA.diamond_composition_uniform_bound
#print axioms PRA.diamond_composition_uniform_bound
#check PRA.diamond_composition_bounded
#print axioms PRA.diamond_composition_bounded
#check PRA.diamond_composition_norm_le
#print axioms PRA.diamond_composition_norm_le
#check PRA.trace_image_operator_add
#print axioms PRA.trace_image_operator_add
#check PRA.trace_image_operator_smul
#print axioms PRA.trace_image_operator_smul
#check PRA.amplification_add
#print axioms PRA.amplification_add
#check PRA.amplification_smul
#print axioms PRA.amplification_smul
#check PRA.amplified_trace_norm_add_le
#print axioms PRA.amplified_trace_norm_add_le
#check PRA.amplified_trace_norm_smul_le
#print axioms PRA.amplified_trace_norm_smul_le
#check PRA.amplified_trace_norm_smul
#print axioms PRA.amplified_trace_norm_smul
#check PRA.diamond_add_bounded
#print axioms PRA.diamond_add_bounded
#check PRA.diamond_add_norm_le
#print axioms PRA.diamond_add_norm_le
#check PRA.diamond_smul_bounded
#print axioms PRA.diamond_smul_bounded
#check PRA.diamond_smul_norm
#print axioms PRA.diamond_smul_norm
#check PRA.diamond_bounded_of_uniform
#print axioms PRA.diamond_bounded_of_uniform
#check PRA.amplified_trace_norm_le_diamond
#print axioms PRA.amplified_trace_norm_le_diamond
#check PRA.all_finite_diamond_norm_nonneg
#print axioms PRA.all_finite_diamond_norm_nonneg
#check PRA.all_finite_diamond_norm_le
#print axioms PRA.all_finite_diamond_norm_le
#check PRA.channel_cp_diamond_bounded
#print axioms PRA.channel_cp_diamond_bounded
#check PRA.channel_cp_diamond_norm_le_one
#print axioms PRA.channel_cp_diamond_norm_le_one
#check PRA.normalized_psd_amplified_norm_lower
#print axioms PRA.normalized_psd_amplified_norm_lower
#check PRA.channel_cp_diamond_norm_eq_one
#print axioms PRA.channel_cp_diamond_norm_eq_one
#check PRA.hermitian_dilation_trace_norm_upper
#print axioms PRA.hermitian_dilation_trace_norm_upper
#check PRA.hermitian_dilation_trace_pair
#print axioms PRA.hermitian_dilation_trace_pair
#check PRA.hermitian_dilation_trace_norm_lower
#print axioms PRA.hermitian_dilation_trace_norm_lower
#check PRA.hermitian_dilation_trace_norm
#print axioms PRA.hermitian_dilation_trace_norm
#check PRA.quantum_directional_budget_smul
#print axioms PRA.quantum_directional_budget_smul
#check PRA.quantum_directional_budget_nonnegative_scale
#print axioms PRA.quantum_directional_budget_nonnegative_scale
#check PRA.quantum_directional_budget_nonneg
#print axioms PRA.quantum_directional_budget_nonneg
#check PRA.line_first_derivative
#print axioms PRA.line_first_derivative
#check PRA.line_second_derivative
#print axioms PRA.line_second_derivative
#check PRA.paired_curve_first_second
#print axioms PRA.paired_curve_first_second
#check PRA.directionBudget_zero
#print axioms PRA.directionBudget_zero
#check PRA.directionBudget_homogeneous
#print axioms PRA.directionBudget_homogeneous
#check PRA.paired_remainder_homogeneous
#print axioms PRA.paired_remainder_homogeneous
#check PRA.evolution_product_derivative
#print axioms PRA.evolution_product_derivative
#check PRA.duhamel_difference_identity
#print axioms PRA.duhamel_difference_identity
#check PRA.duhamel_affine_increment
#print axioms PRA.duhamel_affine_increment
#check PRA.piecewise_duhamel_identity
#print axioms PRA.piecewise_duhamel_identity
#check PRA.duhamel_integral_uniform_bound
#print axioms PRA.duhamel_integral_uniform_bound
#check PRA.variation_family_lipschitz
#print axioms PRA.variation_family_lipschitz
#check PRA.duhamel_endpoint_hasFDerivAt
#print axioms PRA.duhamel_endpoint_hasFDerivAt
#check PRA.piecewise_affine_variation
#print axioms PRA.piecewise_affine_variation
#check PRA.piecewise_evolution_parameter_derivative
#print axioms PRA.piecewise_evolution_parameter_derivative
#check PRA.duhamel_response_kernel_apply
#print axioms PRA.duhamel_response_kernel_apply
#check PRA.duhamel_response_integrable_apply
#print axioms PRA.duhamel_response_integrable_apply
#check PRA.duhamel_response_apply
#print axioms PRA.duhamel_response_apply
#check PRA.duhamel_endpoint_computed_response
#print axioms PRA.duhamel_endpoint_computed_response
#check PRA.finite_response_pointwise_upper
#print axioms PRA.finite_response_pointwise_upper
#check PRA.finite_ambiguity_upper
#print axioms PRA.finite_ambiguity_upper
#check PRA.finite_ambiguity_lower
#print axioms PRA.finite_ambiguity_lower
#check PRA.finite_ambiguity_penrose_bounds
#print axioms PRA.finite_ambiguity_penrose_bounds
#check PRA.zero_separation_ambiguity
#print axioms PRA.zero_separation_ambiguity
#check PRA.finite_ambiguity_maximum_exists
#print axioms PRA.finite_ambiguity_maximum_exists
#check PRA.finite_count_tail_decimal_upper
#print axioms PRA.finite_count_tail_decimal_upper
#check PRA.logarithm_forty_upper
#print axioms PRA.logarithm_forty_upper
#check PRA.finite_count_axis_gap
#print axioms PRA.finite_count_axis_gap
#check PRA.finite_count_sufficient_budget_4982
#print axioms PRA.finite_count_sufficient_budget_4982
#check PRA.finite_count_axis_actual_gain_interval
#print axioms PRA.finite_count_axis_actual_gain_interval
#check PRA.finite_count_zero_damage_interval
#print axioms PRA.finite_count_zero_damage_interval
#check PRA.finite_count_full_decimal_interval
#print axioms PRA.finite_count_full_decimal_interval
#check PRA.rotation_axis_loss_difference
#print axioms PRA.rotation_axis_loss_difference
#check PRA.finite_count_axis_model_gain
#print axioms PRA.finite_count_axis_model_gain
#check PRA.finite_count_zero_model_damage
#print axioms PRA.finite_count_zero_model_damage
#check PRA.shot_power_margin
#print axioms PRA.shot_power_margin
#check PRA.finite_count_bound_strictly_negative
#print axioms PRA.finite_count_bound_strictly_negative
#check PRA.finite_count_tail_constant
#print axioms PRA.finite_count_tail_constant
#check PRA.matrix_whitened_euclidean_norm
#print axioms PRA.matrix_whitened_euclidean_norm
#check PRA.finite_gaussian_worst_risk_lower_bound
#print axioms PRA.finite_gaussian_worst_risk_lower_bound
#check PRA.finite_hamiltonian_directions_apply
#print axioms PRA.finite_hamiltonian_directions_apply
#check PRA.finite_hamiltonian_directions_hermitian
#print axioms PRA.finite_hamiltonian_directions_hermitian
#check PRA.finite_hamiltonian_assembly_integrable
#print axioms PRA.finite_hamiltonian_assembly_integrable
#check PRA.left_linear_ode_contDiff_nat
#print axioms PRA.left_linear_ode_contDiff_nat
#check PRA.iterated_deriv_product_budget_finite
#print axioms PRA.iterated_deriv_product_budget_finite
#check PRA.finite_vector_measure_ext
#print axioms PRA.finite_vector_measure_ext
#check PRA.pair_vector_measure_ext
#print axioms PRA.pair_vector_measure_ext
#check PRA.stepBound_zero
#print axioms PRA.stepBound_zero
#check PRA.toy_constants_valid
#print axioms PRA.toy_constants_valid
#check PRA.stepBound_decomposition
#print axioms PRA.stepBound_decomposition
#check PRA.stepBound_deriv
#print axioms PRA.stepBound_deriv
#check PRA.stepBound_second_deriv
#print axioms PRA.stepBound_second_deriv
#check PRA.stepBound_positive_if_b_le_q
#print axioms PRA.stepBound_positive_if_b_le_q
#check PRA.stepBound_negative_exists_iff
#print axioms PRA.stepBound_negative_exists_iff
#check PRA.stepBound_curvature_positive
#print axioms PRA.stepBound_curvature_positive
#check PRA.stepBound_strictConvex
#print axioms PRA.stepBound_strictConvex
#check PRA.iterated_deriv_triple_product_budget
#print axioms PRA.iterated_deriv_triple_product_budget
#check PRA.FixedHamiltonianPulse.directions_integrable
#print axioms PRA.FixedHamiltonianPulse.directions_integrable
#check PRA.FixedHamiltonianPulse.generator_integrable
#print axioms PRA.FixedHamiltonianPulse.generator_integrable
#check PRA.FixedHamiltonianPulse.generator_continuousAt
#print axioms PRA.FixedHamiltonianPulse.generator_continuousAt
#check PRA.FixedHamiltonianPulse.generator_affine_increment
#print axioms PRA.FixedHamiltonianPulse.generator_affine_increment
#check PRA.FixedHamiltonianPulse.path_initial
#print axioms PRA.FixedHamiltonianPulse.path_initial
#check PRA.FixedHamiltonianPulse.path_piecewise_time_derivative
#print axioms PRA.FixedHamiltonianPulse.path_piecewise_time_derivative
#check PRA.FixedHamiltonianPulse.propagator_reference
#print axioms PRA.FixedHamiltonianPulse.propagator_reference
#check PRA.FixedHamiltonianPulse.propagator_diagonal
#print axioms PRA.FixedHamiltonianPulse.propagator_diagonal
#check PRA.FixedHamiltonianPulse.propagator_backward_derivative
#print axioms PRA.FixedHamiltonianPulse.propagator_backward_derivative
#check PRA.FixedHamiltonianPulse.born_probability_contDiffAt
#print axioms PRA.FixedHamiltonianPulse.born_probability_contDiffAt
#check PRA.FixedHamiltonianPulse.born_probability_third_budget
#print axioms PRA.FixedHamiltonianPulse.born_probability_third_budget
#check PRA.FixedHamiltonianPulse.born_probability_remainder
#print axioms PRA.FixedHamiltonianPulse.born_probability_remainder
#check PRA.FixedHamiltonianPulse.path_volterra_variation
#print axioms PRA.FixedHamiltonianPulse.path_volterra_variation
#check PRA.FixedHamiltonianPulse.path_iterated_derivative
#print axioms PRA.FixedHamiltonianPulse.path_iterated_derivative
#check PRA.FixedHamiltonianPulse.path_amplified_nonzero_derivative_geometry
#print axioms PRA.FixedHamiltonianPulse.path_amplified_nonzero_derivative_geometry
#check PRA.FixedHamiltonianPulse.path_nonzero_choi_geometry
#print axioms PRA.FixedHamiltonianPulse.path_nonzero_choi_geometry
#check PRA.FixedHamiltonianPulse.path_nonzero_input_geometry
#print axioms PRA.FixedHamiltonianPulse.path_nonzero_input_geometry
#check PRA.FixedHamiltonianPulse.born_probability_budget_from_insertions
#print axioms PRA.FixedHamiltonianPulse.born_probability_budget_from_insertions
#check PRA.FixedHamiltonianPulse.target_loss_budget_from_insertions
#print axioms PRA.FixedHamiltonianPulse.target_loss_budget_from_insertions
#check PRA.FixedHamiltonianPulse.target_loss_derivative_budget
#print axioms PRA.FixedHamiltonianPulse.target_loss_derivative_budget
#check PRA.FixedHamiltonianPulse.born_probability_derivative_budget
#print axioms PRA.FixedHamiltonianPulse.born_probability_derivative_budget
#check PRA.FixedHamiltonianPulse.target_loss_contDiffAt
#print axioms PRA.FixedHamiltonianPulse.target_loss_contDiffAt
#check PRA.FixedHamiltonianPulse.target_loss_fourth_mixed_budget
#print axioms PRA.FixedHamiltonianPulse.target_loss_fourth_mixed_budget
#check PRA.FixedHamiltonianPulse.target_loss_paired_remainder
#print axioms PRA.FixedHamiltonianPulse.target_loss_paired_remainder
#check PRA.FixedHamiltonianPulse.path_quantum_derivative_budget
#print axioms PRA.FixedHamiltonianPulse.path_quantum_derivative_budget
#check PRA.FixedHamiltonianPulse.path_unique
#print axioms PRA.FixedHamiltonianPulse.path_unique
#check PRA.piecewise_on_partition_integrable
#print axioms PRA.piecewise_on_partition_integrable
#check PRA.piecewise_on_partition_continuousAt
#print axioms PRA.piecewise_on_partition_continuousAt
#check PRA.full_insertion_map_bounded
#print axioms PRA.full_insertion_map_bounded
#check PRA.full_insertion_map_norm_le
#print axioms PRA.full_insertion_map_norm_le
#check PRA.identity_channel_cp
#print axioms PRA.identity_channel_cp
#check PRA.full_insertion_cost_nonneg
#print axioms PRA.full_insertion_cost_nonneg
#check PRA.full_insertion_chain_budget
#print axioms PRA.full_insertion_chain_budget
#check PRA.full_insertion_chain_action_bound
#print axioms PRA.full_insertion_chain_action_bound
#check PRA.joint_gaussian_block_conditioning
#print axioms PRA.joint_gaussian_block_conditioning
#check PRA.positive_block_upper_left
#print axioms PRA.positive_block_upper_left
#check PRA.inverse_covariance_schur
#print axioms PRA.inverse_covariance_schur
#check PRA.gaussian_precision_block_conditional
#print axioms PRA.gaussian_precision_block_conditional
#check PRA.gaussian_block_independence
#print axioms PRA.gaussian_block_independence
#check PRA.candidate_measurement_posterior_and_value
#print axioms PRA.candidate_measurement_posterior_and_value
#check PRA.independent_gaussian_concatenation
#print axioms PRA.independent_gaussian_concatenation
#check PRA.control_response_risk
#print axioms PRA.control_response_risk
#check PRA.finite_diagnostic_control_risk
#print axioms PRA.finite_diagnostic_control_risk
#check PRA.positive_block_lower_right
#print axioms PRA.positive_block_lower_right
#check PRA.gaussian_precision_schur_marginal
#print axioms PRA.gaussian_precision_schur_marginal
#check PRA.gaussian_orthogonal_schur_marginal
#print axioms PRA.gaussian_orthogonal_schur_marginal
#check PRA.gaussian_covariance_kernel_risk
#print axioms PRA.gaussian_covariance_kernel_risk
#check PRA.real_vector_norm_euclidean
#print axioms PRA.real_vector_norm_euclidean
#check PRA.real_vector_norm_smul
#print axioms PRA.real_vector_norm_smul
#check PRA.posterior_gate_weighted_risk
#print axioms PRA.posterior_gate_weighted_risk
#check PRA.posterior_corrected_risk_from_observations
#print axioms PRA.posterior_corrected_risk_from_observations
#check PRA.scalar_measurement_covariance_action
#print axioms PRA.scalar_measurement_covariance_action
#check PRA.scalar_measurement_loss_variance_decrease
#print axioms PRA.scalar_measurement_loss_variance_decrease
#check PRA.gaussian_diagonal_block_marginals
#print axioms PRA.gaussian_diagonal_block_marginals
#check PRA.gaussian_diagonal_blocks_independent
#print axioms PRA.gaussian_diagonal_blocks_independent
#check PRA.gaussian_direction_model
#print axioms PRA.gaussian_direction_model
#check PRA.gaussian_direction_residual_common
#print axioms PRA.gaussian_direction_residual_common
#check PRA.direction_row_unit
#print axioms PRA.direction_row_unit
#check PRA.direction_residual_transpose
#print axioms PRA.direction_residual_transpose
#check PRA.direction_row_residual_zero
#print axioms PRA.direction_row_residual_zero
#check PRA.direction_residual_row_zero
#print axioms PRA.direction_residual_row_zero
#check PRA.direction_residual_idempotent
#print axioms PRA.direction_residual_idempotent
#check PRA.direction_row_mulVec
#print axioms PRA.direction_row_mulVec
#check PRA.direction_transpose_scalar
#print axioms PRA.direction_transpose_scalar
#check PRA.direction_residual_q
#print axioms PRA.direction_residual_q
#check PRA.direction_reconstruction
#print axioms PRA.direction_reconstruction
#check PRA.gaussian_direction_joint
#print axioms PRA.gaussian_direction_joint
#check PRA.gaussian_direction_decomposition
#print axioms PRA.gaussian_direction_decomposition
#check PRA.independent_gaussian_finite_sum
#print axioms PRA.independent_gaussian_finite_sum
#check PRA.regression_gain_information
#print axioms PRA.regression_gain_information
#check PRA.independent_complex_mgf_add
#print axioms PRA.independent_complex_mgf_add
#check PRA.gaussian_independent_sum
#print axioms PRA.gaussian_independent_sum
#check PRA.measurable_kernel_square_loss
#print axioms PRA.measurable_kernel_square_loss
#check PRA.two_point_kernel_maximum_risk
#print axioms PRA.two_point_kernel_maximum_risk
#check PRA.gaussian_product_kernel_risk
#print axioms PRA.gaussian_product_kernel_risk
#check PRA.real_linear_form_pullback
#print axioms PRA.real_linear_form_pullback
#check PRA.covariance_quadratic_dot
#print axioms PRA.covariance_quadratic_dot
#check PRA.covariance_linear_pullback
#print axioms PRA.covariance_linear_pullback
#check PRA.gaussian_linear_image
#print axioms PRA.gaussian_linear_image
#check PRA.gaussian_marginal_inl
#print axioms PRA.gaussian_marginal_inl
#check PRA.gaussian_schur_marginal
#print axioms PRA.gaussian_schur_marginal
#check PRA.posterior_precision_posdef
#print axioms PRA.posterior_precision_posdef
#check PRA.posterior_information_mean_update
#print axioms PRA.posterior_information_mean_update
#check PRA.covariance_information_update
#print axioms PRA.covariance_information_update
#check PRA.schur_marginal_covariance
#print axioms PRA.schur_marginal_covariance
#check PRA.sequential_information_equals_batch
#print axioms PRA.sequential_information_equals_batch
#check PRA.gaussian_gate_variance
#print axioms PRA.gaussian_gate_variance
#check PRA.gaussian_law_exponential_integrable
#print axioms PRA.gaussian_law_exponential_integrable
#check PRA.gaussian_law_interior_exp_set
#print axioms PRA.gaussian_law_interior_exp_set
#check PRA.gaussian_law_moments
#print axioms PRA.gaussian_law_moments
#check PRA.gaussian_coordinate_moments
#print axioms PRA.gaussian_coordinate_moments
#check PRA.kernel_square_risk_map
#print axioms PRA.kernel_square_risk_map
#check PRA.gaussian_direction_kernel_risk
#print axioms PRA.gaussian_direction_kernel_risk
#check PRA.gaussian_zero_cdf
#print axioms PRA.gaussian_zero_cdf
#check PRA.same_observation_kernel_risk
#print axioms PRA.same_observation_kernel_risk
#check PRA.real_vector_norm_square
#print axioms PRA.real_vector_norm_square
#check PRA.real_vector_norm_zero_iff
#print axioms PRA.real_vector_norm_zero_iff
#check PRA.gaussian_identity_covariance_kernel_risk
#print axioms PRA.gaussian_identity_covariance_kernel_risk
#check PRA.orthogonal_covariance_inverse
#print axioms PRA.orthogonal_covariance_inverse
#check PRA.orthogonal_precision_posdef
#print axioms PRA.orthogonal_precision_posdef
#check PRA.gaussian_orthogonal_information
#print axioms PRA.gaussian_orthogonal_information
#check PRA.gaussian_left_density_order
#print axioms PRA.gaussian_left_density_order
#check PRA.gaussian_right_density_order
#print axioms PRA.gaussian_right_density_order
#check PRA.gaussian_left_tail_shift
#print axioms PRA.gaussian_left_tail_shift
#check PRA.gaussian_reflected_tail
#print axioms PRA.gaussian_reflected_tail
#check PRA.scalar_gaussian_overlap
#print axioms PRA.scalar_gaussian_overlap
#check PRA.gaussian_posterior_information
#print axioms PRA.gaussian_posterior_information
#check PRA.gaussian_regression_general_joint
#print axioms PRA.gaussian_regression_general_joint
#check PRA.gaussian_posterior_general
#print axioms PRA.gaussian_posterior_general
#check PRA.gaussian_coordinate_cross_moment
#print axioms PRA.gaussian_coordinate_cross_moment
#check PRA.gaussian_shifted_cross_moment
#print axioms PRA.gaussian_shifted_cross_moment
#check PRA.gaussian_quadratic_risk
#print axioms PRA.gaussian_quadratic_risk
#check PRA.observation_covariance_blocks
#print axioms PRA.observation_covariance_blocks
#check PRA.regression_decorrelation_blocks
#print axioms PRA.regression_decorrelation_blocks
#check PRA.innovation_covariance_posdef
#print axioms PRA.innovation_covariance_posdef
#check PRA.regression_gain_innovation
#print axioms PRA.regression_gain_innovation
#check PRA.regression_covariance_information
#print axioms PRA.regression_covariance_information
#check PRA.observation_vector_blocks
#print axioms PRA.observation_vector_blocks
#check PRA.residual_vector_blocks
#print axioms PRA.residual_vector_blocks
#check PRA.gaussian_observation_joint
#print axioms PRA.gaussian_observation_joint
#check PRA.gaussian_regression_residual_joint
#print axioms PRA.gaussian_regression_residual_joint
#check PRA.gaussian_posterior_regression
#print axioms PRA.gaussian_posterior_regression
#check PRA.ofReal_min_eq
#print axioms PRA.ofReal_min_eq
#check PRA.scalar_gaussian_maximum_risk
#print axioms PRA.scalar_gaussian_maximum_risk
#check PRA.gaussian_ancillary_mass
#print axioms PRA.gaussian_ancillary_mass
#check PRA.gaussian_ancillary_maximum_risk
#print axioms PRA.gaussian_ancillary_maximum_risk
#check PRA.gaussian_affine_projection_law
#print axioms PRA.gaussian_affine_projection_law
#check PRA.gaussian_loss_difference_law
#print axioms PRA.gaussian_loss_difference_law
#check PRA.gaussian_quantile_harm_bound
#print axioms PRA.gaussian_quantile_harm_bound
#check PRA.gaussian_vector_map_law
#print axioms PRA.gaussian_vector_map_law
#check PRA.gaussian_vector_translation
#print axioms PRA.gaussian_vector_translation
#check PRA.gaussian_translated_law
#print axioms PRA.gaussian_translated_law
#check PRA.positive_covariance_whitener
#print axioms PRA.positive_covariance_whitener
#check PRA.gaussian_whitening_from_covariance
#print axioms PRA.gaussian_whitening_from_covariance
#check PRA.kernel_response_upper
#print axioms PRA.kernel_response_upper
#check PRA.hidden_diameter
#print axioms PRA.hidden_diameter
#check PRA.restricted_min_gain_le
#print axioms PRA.restricted_min_gain_le
#check PRA.restricted_diagnostic_bound
#print axioms PRA.restricted_diagnostic_bound
#check PRA.projection_composition_norm
#print axioms PRA.projection_composition_norm
#check PRA.orthogonal_control_floor
#print axioms PRA.orthogonal_control_floor
#check PRA.orthogonal_control_floor_le
#print axioms PRA.orthogonal_control_floor_le
#check PRA.hamiltonian_diamond_norm_integrable
#print axioms PRA.hamiltonian_diamond_norm_integrable
#check PRA.hamiltonian_diamond_norm_continuousAt
#print axioms PRA.hamiltonian_diamond_norm_continuousAt
#check PRA.hamiltonian_direction_add
#print axioms PRA.hamiltonian_direction_add
#check PRA.hamiltonian_direction_real_smul
#print axioms PRA.hamiltonian_direction_real_smul
#check PRA.hamiltonian_diamond_norm_zero
#print axioms PRA.hamiltonian_diamond_norm_zero
#check PRA.hamiltonian_diamond_norm_sub_le
#print axioms PRA.hamiltonian_diamond_norm_sub_le
#check PRA.hamiltonian_diamond_norm_difference
#print axioms PRA.hamiltonian_diamond_norm_difference
#check PRA.hamiltonian_diamond_norm_lipschitz
#print axioms PRA.hamiltonian_diamond_norm_lipschitz
#check PRA.amplification_star_preserving
#print axioms PRA.amplification_star_preserving
#check PRA.amplification_trace_annihilating
#print axioms PRA.amplification_trace_annihilating
#check PRA.hamiltonian_direction_star
#print axioms PRA.hamiltonian_direction_star
#check PRA.hamiltonian_direction_trace_zero
#print axioms PRA.hamiltonian_direction_trace_zero
#check PRA.hamiltonian_amplification_hermitian
#print axioms PRA.hamiltonian_amplification_hermitian
#check PRA.euclidean_product_column_norm_sq
#print axioms PRA.euclidean_product_column_norm_sq
#check PRA.hamiltonian_lift_action
#print axioms PRA.hamiltonian_lift_action
#check PRA.hamiltonian_lift_norm_le
#print axioms PRA.hamiltonian_lift_norm_le
#check PRA.hamiltonian_direction_amplification
#print axioms PRA.hamiltonian_direction_amplification
#check PRA.hamiltonian_amplified_trace_norm_bound
#print axioms PRA.hamiltonian_amplified_trace_norm_bound
#check PRA.hamiltonian_amplified_operator_norm_bound
#print axioms PRA.hamiltonian_amplified_operator_norm_bound
#check PRA.hamiltonian_diamond_bounded
#print axioms PRA.hamiltonian_diamond_bounded
#check PRA.hamiltonian_diamond_norm_bound
#print axioms PRA.hamiltonian_diamond_norm_bound
#check PRA.hamiltonian_family_generator_integrable
#print axioms PRA.hamiltonian_family_generator_integrable
#check PRA.hamiltonian_family_generator_bounded
#print axioms PRA.hamiltonian_family_generator_bounded
#check PRA.hamiltonian_family_budget_integrable
#print axioms PRA.hamiltonian_family_budget_integrable
#check PRA.hamiltonian_family_budget_continuousAt
#print axioms PRA.hamiltonian_family_budget_continuousAt
#check PRA.hermitian_dilation_isHermitian
#print axioms PRA.hermitian_dilation_isHermitian
#check PRA.hermitian_dilation_square
#print axioms PRA.hermitian_dilation_square
#check PRA.hermitian_dilation_operator_norm
#print axioms PRA.hermitian_dilation_operator_norm
#check PRA.matrix_trace_fromBlocks
#print axioms PRA.matrix_trace_fromBlocks
#check PRA.hermitian_dilation_trace_mul
#print axioms PRA.hermitian_dilation_trace_mul
#check PRA.hermitian_real_dimension
#print axioms PRA.hermitian_real_dimension
#check PRA.real_sign_choice_square
#print axioms PRA.real_sign_choice_square
#check PRA.real_sign_choice_product
#print axioms PRA.real_sign_choice_product
#check PRA.hermitian_sign_pair
#print axioms PRA.hermitian_sign_pair
#check PRA.hermitian_trace_norm_spectral
#print axioms PRA.hermitian_trace_norm_spectral
#check PRA.matrix_trace_norm_triangle
#print axioms PRA.matrix_trace_norm_triangle
#check PRA.matrix_trace_norm_nonneg
#print axioms PRA.matrix_trace_norm_nonneg
#check PRA.matrix_trace_norm_neg
#print axioms PRA.matrix_trace_norm_neg
#check PRA.local_c3_quadratic_remainder
#print axioms PRA.local_c3_quadratic_remainder
#check PRA.sine_local_cubic_remainder
#print axioms PRA.sine_local_cubic_remainder
#check PRA.cosine_local_cubic_remainder
#print axioms PRA.cosine_local_cubic_remainder
#check PRA.pure_target_loss_identity
#print axioms PRA.pure_target_loss_identity
#check PRA.centered_target_bound
#print axioms PRA.centered_target_bound
#check PRA.quadratic_loss_change_operator
#print axioms PRA.quadratic_loss_change_operator
#check PRA.c_opt_rank_one_identity
#print axioms PRA.c_opt_rank_one_identity
#check PRA.c_opt_rank_one_nonnegative
#print axioms PRA.c_opt_rank_one_nonnegative
#check PRA.identity_volterra_symmetric_budget
#print axioms PRA.identity_volterra_symmetric_budget
#check PRA.identity_volterra_ordered_factorial_budget
#print axioms PRA.identity_volterra_ordered_factorial_budget
#check PRA.shifted_residual_kernel_apply
#print axioms PRA.shifted_residual_kernel_apply
#check PRA.shifted_residual_compProd
#print axioms PRA.shifted_residual_compProd
#check PRA.conditional_shift_of_independence
#print axioms PRA.conditional_shift_of_independence
#check PRA.supplemental_dimension_lower_bound
#print axioms PRA.supplemental_dimension_lower_bound
#check PRA.finite_menu_rank_iff
#print axioms PRA.finite_menu_rank_iff
#check PRA.ideal_completion_attainable
#print axioms PRA.ideal_completion_attainable
#check PRA.linear_repairability_iff
#print axioms PRA.linear_repairability_iff
#check PRA.insertion_chain_hermitian
#print axioms PRA.insertion_chain_hermitian
#check PRA.insertion_chain_norm_bound
#print axioms PRA.insertion_chain_norm_bound
#check PRA.insertion_chain_trace_zero
#print axioms PRA.insertion_chain_trace_zero
#check PRA.insertion_chain_effect_bound
#print axioms PRA.insertion_chain_effect_bound
#check PRA.iterated_deriv_linear_functional
#print axioms PRA.iterated_deriv_linear_functional
#check PRA.iterated_deriv_linear_functional_bound
#print axioms PRA.iterated_deriv_linear_functional_bound
#check PRA.same_diagnostic_iff_kernel
#print axioms PRA.same_diagnostic_iff_kernel
#check PRA.factorization_iff_kernel
#print axioms PRA.factorization_iff_kernel
#check PRA.kernel_condition_for_augmented_diagnostic
#print axioms PRA.kernel_condition_for_augmented_diagnostic
#check PRA.nuisance_aliasing
#print axioms PRA.nuisance_aliasing
#check PRA.iterated_deriv_left_linear_ode
#print axioms PRA.iterated_deriv_left_linear_ode
#check PRA.iterated_deriv_left_linear_ode_bound
#print axioms PRA.iterated_deriv_left_linear_ode_bound
#check PRA.log_chart_amplitude_derivative
#print axioms PRA.log_chart_amplitude_derivative
#check PRA.log_chart_choi_differentiable
#print axioms PRA.log_chart_choi_differentiable
#check PRA.log_chart_choi_jacobian_metric
#print axioms PRA.log_chart_choi_jacobian_metric
#check PRA.log_chart_choi_gram
#print axioms PRA.log_chart_choi_gram
#check PRA.iterated_derivative_const_sub
#print axioms PRA.iterated_derivative_const_sub
#check PRA.channel_target_loss_iterated_derivative_half
#print axioms PRA.channel_target_loss_iterated_derivative_half
#check PRA.maximum_hidden_endpoint_variation
#print axioms PRA.maximum_hidden_endpoint_variation
#check PRA.clipped_step_feasible
#print axioms PRA.clipped_step_feasible
#check PRA.zero_repair_minimizes_when_condition_fails
#print axioms PRA.zero_repair_minimizes_when_condition_fails
#check PRA.nonzero_repair_and_proportion
#print axioms PRA.nonzero_repair_and_proportion
#check PRA.iterated_fderiv_eventually_eq
#print axioms PRA.iterated_fderiv_eventually_eq
#check PRA.matrix_iterated_derivative_hermitian
#print axioms PRA.matrix_iterated_derivative_hermitian
#check PRA.matrix_iterated_derivative_traceless
#print axioms PRA.matrix_iterated_derivative_traceless
#check PRA.matrix_iterated_derivative_effect_half
#print axioms PRA.matrix_iterated_derivative_effect_half
#check PRA.effect_expectation_iterated_derivative_half
#print axioms PRA.effect_expectation_iterated_derivative_half
#check PRA.psd_trace_product_nonneg
#print axioms PRA.psd_trace_product_nonneg
#check PRA.effect_psd_trace_interval
#print axioms PRA.effect_psd_trace_interval
#check PRA.matrix_traceless_effect_half
#print axioms PRA.matrix_traceless_effect_half
#check PRA.normalized_psd_trace_norm_one
#print axioms PRA.normalized_psd_trace_norm_one
#check PRA.matrix_hilbert_inner_complex
#print axioms PRA.matrix_hilbert_inner_complex
#check PRA.matrix_hilbert_inner
#print axioms PRA.matrix_hilbert_inner
#check PRA.hermitian_frobenius_square
#print axioms PRA.hermitian_frobenius_square
#check PRA.choi_pure_target_loss_identity
#print axioms PRA.choi_pure_target_loss_identity
#check PRA.matrix_hermitian_integral_ae
#print axioms PRA.matrix_hermitian_integral_ae
#check PRA.matrix_traceless_integral_ae
#print axioms PRA.matrix_traceless_integral_ae
#check PRA.matrix_hermitian_interval_integral
#print axioms PRA.matrix_hermitian_interval_integral
#check PRA.matrix_traceless_interval_integral
#print axioms PRA.matrix_traceless_interval_integral
#check PRA.matrix_positive_part_psd
#print axioms PRA.matrix_positive_part_psd
#check PRA.matrix_negative_part_psd
#print axioms PRA.matrix_negative_part_psd
#check PRA.matrix_jordan_difference
#print axioms PRA.matrix_jordan_difference
#check PRA.trace_unitary_conjugate
#print axioms PRA.trace_unitary_conjugate
#check PRA.hermitian_trace_spectral
#print axioms PRA.hermitian_trace_spectral
#check PRA.positive_matrix_trace_norm
#print axioms PRA.positive_matrix_trace_norm
#check PRA.matrix_jordan_trace_budget
#print axioms PRA.matrix_jordan_trace_budget
#check PRA.matrix_trace_pair_apply
#print axioms PRA.matrix_trace_pair_apply
#check PRA.matrix_operator_entry_bound
#print axioms PRA.matrix_operator_entry_bound
#check PRA.unitary_conjugate_operator_norm
#print axioms PRA.unitary_conjugate_operator_norm
#check PRA.hermitian_trace_pair_spectral
#print axioms PRA.hermitian_trace_pair_spectral
#check PRA.hermitian_trace_pair_bound
#print axioms PRA.hermitian_trace_pair_bound
#check PRA.matrix_trace_norm_mul_left
#print axioms PRA.matrix_trace_norm_mul_left
#check PRA.matrix_trace_norm_mul_right
#print axioms PRA.matrix_trace_norm_mul_right
#check PRA.matrix_trace_norm_sub
#print axioms PRA.matrix_trace_norm_sub
#check PRA.matrix_trace_norm_complex_smul_bound
#print axioms PRA.matrix_trace_norm_complex_smul_bound
#check PRA.hamiltonian_direction_trace_norm_bound
#print axioms PRA.hamiltonian_direction_trace_norm_bound
#check PRA.matrix_trace_pair_conjTranspose
#print axioms PRA.matrix_trace_pair_conjTranspose
#check PRA.matrix_trace_norm_conjTranspose_le
#print axioms PRA.matrix_trace_norm_conjTranspose_le
#check PRA.matrix_trace_norm_conjTranspose
#print axioms PRA.matrix_trace_norm_conjTranspose
#check PRA.mixed_budget_product_derivative
#print axioms PRA.mixed_budget_product_derivative
#check PRA.mixed_budget_product_integral
#print axioms PRA.mixed_budget_product_integral
#check PRA.mixed_budget_no_factorial
#print axioms PRA.mixed_budget_no_factorial
#check PRA.piecewise_mixed_budget_product_integral
#print axioms PRA.piecewise_mixed_budget_product_integral
#check PRA.fourth_direction_partial_third
#print axioms PRA.fourth_direction_partial_third
#check PRA.iterated_deriv_affine_line
#print axioms PRA.iterated_deriv_affine_line
#check PRA.fourth_direction_partial_curve
#print axioms PRA.fourth_direction_partial_curve
#check PRA.finite_dimensional_norm_attainer
#print axioms PRA.finite_dimensional_norm_attainer
#check PRA.c2_directional_curve
#print axioms PRA.c2_directional_curve
#check PRA.directional_derivative
#print axioms PRA.directional_derivative
#check PRA.nonlinear_hidden_witness
#print axioms PRA.nonlinear_hidden_witness
#check PRA.matrix_psd_nonnegative_real_smul
#print axioms PRA.matrix_psd_nonnegative_real_smul
#check PRA.normalized_bell_input_entry
#print axioms PRA.normalized_bell_input_entry
#check PRA.normalized_bell_input_psd
#print axioms PRA.normalized_bell_input_psd
#check PRA.normalized_bell_input_trace
#print axioms PRA.normalized_bell_input_trace
#check PRA.normalized_choi_is_bell_amplification
#print axioms PRA.normalized_choi_is_bell_amplification
#check PRA.normalized_choi_trace_norm_bound
#print axioms PRA.normalized_choi_trace_norm_bound
#check PRA.coordinate_box_bound
#print axioms PRA.coordinate_box_bound
#check PRA.box_support_bound
#print axioms PRA.box_support_bound
#check PRA.expanded_interval
#print axioms PRA.expanded_interval
#check PRA.expanded_interval_midrad
#print axioms PRA.expanded_interval_midrad
#check PRA.box_support_zero
#print axioms PRA.box_support_zero
#check PRA.le_functionSupport
#print axioms PRA.le_functionSupport
#check PRA.exact_box_support
#print axioms PRA.exact_box_support
#check PRA.observation_bound_pointwise
#print axioms PRA.observation_bound_pointwise
#check PRA.observation_bound_supremum
#print axioms PRA.observation_bound_supremum
#check PRA.zero_multiplier_recovers_pair
#print axioms PRA.zero_multiplier_recovers_pair
#check PRA.harmful_deployment_subset_failure
#print axioms PRA.harmful_deployment_subset_failure
#check PRA.joint_risk_bound
#print axioms PRA.joint_risk_bound
#check PRA.observation_bound_from_derivative_budgets
#print axioms PRA.observation_bound_from_derivative_budgets
#check PRA.observation_bound_from_fixed_pulses
#print axioms PRA.observation_bound_from_fixed_pulses
#check PRA.fold_information_sum
#print axioms PRA.fold_information_sum
#check PRA.fold_information_append
#print axioms PRA.fold_information_append
#check PRA.fold_information_enumeration
#print axioms PRA.fold_information_enumeration
#check PRA.third_direction_along_correction
#print axioms PRA.third_direction_along_correction
#check PRA.fourth_direction_continuous_on_path
#print axioms PRA.fourth_direction_continuous_on_path
#check PRA.paired_third_integral_identity
#print axioms PRA.paired_third_integral_identity
#check PRA.paired_third_budget_from_fourth
#print axioms PRA.paired_third_budget_from_fourth
#check PRA.scalar_second_integral_identity
#print axioms PRA.scalar_second_integral_identity
#check PRA.paired_second_integral_remainder
#print axioms PRA.paired_second_integral_remainder
#check PRA.directional_jet_derivative
#print axioms PRA.directional_jet_derivative
#check PRA.paired_jet_derivative
#print axioms PRA.paired_jet_derivative
#check PRA.paired_curve_contDiffOn
#print axioms PRA.paired_curve_contDiffOn
#check PRA.iterated_deriv_pair_jet
#print axioms PRA.iterated_deriv_pair_jet
#check PRA.paired_loss_taylor_from_fourth_budget
#print axioms PRA.paired_loss_taylor_from_fourth_budget
#check PRA.rotateX_preserves_plusX
#print axioms PRA.rotateX_preserves_plusX
#check PRA.rotation_born_probability
#print axioms PRA.rotation_born_probability
#check PRA.hamiltonian_lift_conjTranspose
#print axioms PRA.hamiltonian_lift_conjTranspose
#check PRA.unitary_conjugation_amplification
#print axioms PRA.unitary_conjugation_amplification
#check PRA.unitary_conjugation_completely_positive
#print axioms PRA.unitary_conjugation_completely_positive
#check PRA.unitary_conjugation_product
#print axioms PRA.unitary_conjugation_product
#check PRA.unitary_conjugation_identity
#print axioms PRA.unitary_conjugation_identity
#check PRA.unitary_conjugation_linear_ode
#print axioms PRA.unitary_conjugation_linear_ode
#check PRA.hamiltonian_conjugation_generator
#print axioms PRA.hamiltonian_conjugation_generator
#check PRA.indexed_pauli_channel_ode
#print axioms PRA.indexed_pauli_channel_ode
#check PRA.indexed_pauli_rotation_contDiff
#print axioms PRA.indexed_pauli_rotation_contDiff
#check PRA.indexed_pauli_channel_contDiff
#print axioms PRA.indexed_pauli_channel_contDiff
#check PRA.amplified_pauli_curve_ode
#print axioms PRA.amplified_pauli_curve_ode
#check PRA.amplified_pauli_curve_norm
#print axioms PRA.amplified_pauli_curve_norm
#check PRA.amplified_pauli_generator_norm
#print axioms PRA.amplified_pauli_generator_norm
#check PRA.amplified_pauli_iterated_deriv_budget
#print axioms PRA.amplified_pauli_iterated_deriv_budget
#check PRA.amplified_pauli_curve_contDiff
#print axioms PRA.amplified_pauli_curve_contDiff
#check PRA.amplified_three_rotation_curve_budget
#print axioms PRA.amplified_three_rotation_curve_budget
#check PRA.pauli_hamiltonian_direction_bound
#print axioms PRA.pauli_hamiltonian_direction_bound
#check PRA.plus_x_density_psd
#print axioms PRA.plus_x_density_psd
#check PRA.plus_x_density_trace
#print axioms PRA.plus_x_density_trace
#check PRA.z_hamiltonian_direction_diamond_exact
#print axioms PRA.z_hamiltonian_direction_diamond_exact
#check PRA.z_hamiltonian_direction_diamond_scaled
#print axioms PRA.z_hamiltonian_direction_diamond_scaled
#check PRA.pauliX_diagonalization
#print axioms PRA.pauliX_diagonalization
#check PRA.pauliY_diagonalization
#print axioms PRA.pauliY_diagonalization
#check PRA.rotateZ_exponential
#print axioms PRA.rotateZ_exponential
#check PRA.rotateX_exponential
#print axioms PRA.rotateX_exponential
#check PRA.rotateY_exponential
#print axioms PRA.rotateY_exponential
#check PRA.three_rotation_normalized_trace
#print axioms PRA.three_rotation_normalized_trace
#check PRA.penrose_kernel_projection
#print axioms PRA.penrose_kernel_projection
#check PRA.hidden_diameter_penrose
#print axioms PRA.hidden_diameter_penrose
#check PRA.physical_insertion_bound
#print axioms PRA.physical_insertion_bound
#check PRA.physical_insertion_effect_bound
#print axioms PRA.physical_insertion_effect_bound
#check PRA.hamiltonian_insertion_effect_bound
#print axioms PRA.hamiltonian_insertion_effect_bound
#check PRA.product_budget_integrand_integrable
#print axioms PRA.product_budget_integrand_integrable
#check PRA.piecewise_product_budget_identity
#print axioms PRA.piecewise_product_budget_identity
#check PRA.piecewise_hamiltonian_choi_effect_budget
#print axioms PRA.piecewise_hamiltonian_choi_effect_budget
#check PRA.interval_integrable_continuous_piece_extension
#print axioms PRA.interval_integrable_continuous_piece_extension
#check PRA.finite_piecewise_coefficient_integrable
#print axioms PRA.finite_piecewise_coefficient_integrable
#check PRA.piecewise_evolution_iteratedFDeriv
#print axioms PRA.piecewise_evolution_iteratedFDeriv
#check PRA.piecewise_hamiltonian_target_loss_budget
#print axioms PRA.piecewise_hamiltonian_target_loss_budget
#check PRA.piecewise_hamiltonian_born_budget
#print axioms PRA.piecewise_hamiltonian_born_budget
#check PRA.piecewise_hamiltonian_quantum_derivative_budget
#print axioms PRA.piecewise_hamiltonian_quantum_derivative_budget
#check PRA.iterated_deriv_product_budget
#print axioms PRA.iterated_deriv_product_budget
#check PRA.quadratic_adjustment
#print axioms PRA.quadratic_adjustment
#check PRA.quadraticEval_continuous
#print axioms PRA.quadraticEval_continuous
#check PRA.quadratic_pullback_evaluation
#print axioms PRA.quadratic_pullback_evaluation
#check PRA.quadratic_support_bounded
#print axioms PRA.quadratic_support_bounded
#check PRA.quadratic_support_attained
#print axioms PRA.quadratic_support_attained
#check PRA.observation_constrained_quadratic_bound
#print axioms PRA.observation_constrained_quadratic_bound
#check PRA.observation_constrained_quadratic_sup
#print axioms PRA.observation_constrained_quadratic_sup
#check PRA.quantum_volterra_iterated_derivative_budget
#print axioms PRA.quantum_volterra_iterated_derivative_budget
#check PRA.quantum_symmetric_volterra_budget
#print axioms PRA.quantum_symmetric_volterra_budget
#check PRA.unitary_choi_formula
#print axioms PRA.unitary_choi_formula
#check PRA.depolarized_choi_formula
#print axioms PRA.depolarized_choi_formula
#check PRA.qubit_choi_target_fidelity
#print axioms PRA.qubit_choi_target_fidelity
#check PRA.rotation_process_loss
#print axioms PRA.rotation_process_loss
#check PRA.rank_one_curve_derivative
#print axioms PRA.rank_one_curve_derivative
#check PRA.matrix_rank_one_star
#print axioms PRA.matrix_rank_one_star
#check PRA.matrix_rank_one_trace
#print axioms PRA.matrix_rank_one_trace
#check PRA.matrix_rank_one_mul
#print axioms PRA.matrix_rank_one_mul
#check PRA.matrix_rank_one_self_hermitian
#print axioms PRA.matrix_rank_one_self_hermitian
#check PRA.matrix_rank_one_projector
#print axioms PRA.matrix_rank_one_projector
#check PRA.pure_rank_one_choi_loss
#print axioms PRA.pure_rank_one_choi_loss
#check PRA.pure_choi_tangent_metric
#print axioms PRA.pure_choi_tangent_metric
#check PRA.isometric_response_operator_norm
#print axioms PRA.isometric_response_operator_norm
#check PRA.hidden_gain_coordinate_invariance
#print axioms PRA.hidden_gain_coordinate_invariance
#check PRA.response_difference_coordinate_norm
#print axioms PRA.response_difference_coordinate_norm
#check PRA.response_coordinate_derivative
#print axioms PRA.response_coordinate_derivative
#check PRA.orthonormal_basis_coordinate_norm
#print axioms PRA.orthonormal_basis_coordinate_norm
#check PRA.restricted_scalar_bound
#print axioms PRA.restricted_scalar_bound
#check PRA.purity_loss_identity
#print axioms PRA.purity_loss_identity
#check PRA.quadratic_loss_change
#print axioms PRA.quadratic_loss_change
#check PRA.c_opt_scalar_decrease
#print axioms PRA.c_opt_scalar_decrease
#check PRA.c_opt_scalar_nonnegative
#print axioms PRA.c_opt_scalar_nonnegative
#check PRA.cubic_ball_bound
#print axioms PRA.cubic_ball_bound
#check PRA.scalarJet_const
#print axioms PRA.scalarJet_const
#check PRA.scalarJet_add
#print axioms PRA.scalarJet_add
#check PRA.scalarJet_neg
#print axioms PRA.scalarJet_neg
#check PRA.scalarJet_sub
#print axioms PRA.scalarJet_sub
#check PRA.scalarJet_mul
#print axioms PRA.scalarJet_mul
#check PRA.scalarJet_cos_affine
#print axioms PRA.scalarJet_cos_affine
#check PRA.scalarJet_sin_affine
#print axioms PRA.scalarJet_sin_affine
#check PRA.scalar_volterra_generator_apply
#print axioms PRA.scalar_volterra_generator_apply
#check PRA.scalar_volterra_generator_integrable
#print axioms PRA.scalar_volterra_generator_integrable
#check PRA.scalar_volterra_generator_norm
#print axioms PRA.scalar_volterra_generator_norm
#check PRA.fold_precision_posdef
#print axioms PRA.fold_precision_posdef
#check PRA.sequential_precision_posdef
#print axioms PRA.sequential_precision_posdef
#check PRA.sequential_covariance_inverse
#print axioms PRA.sequential_covariance_inverse
#check PRA.sequential_mean_information
#print axioms PRA.sequential_mean_information
#check PRA.sequential_covariance_update
#print axioms PRA.sequential_covariance_update
#check PRA.sequential_information_update
#print axioms PRA.sequential_information_update
#check PRA.sequential_batch_actual_posterior
#print axioms PRA.sequential_batch_actual_posterior
#check PRA.local_c2_linear_remainder
#print axioms PRA.local_c2_linear_remainder
#check PRA.local_c2_zero_derivative
#print axioms PRA.local_c2_zero_derivative
#check PRA.squared_norm_difference_bound
#print axioms PRA.squared_norm_difference_bound
#check PRA.local_c2_squared_norm_remainder
#print axioms PRA.local_c2_squared_norm_remainder
#check PRA.truncated_factor_response
#print axioms PRA.truncated_factor_response
#check PRA.truncated_factor_rank
#print axioms PRA.truncated_factor_rank
#check PRA.scalar_second_order_taylor_bound
#print axioms PRA.scalar_second_order_taylor_bound
#check PRA.half_budget_taylor_bound
#print axioms PRA.half_budget_taylor_bound
#check PRA.interval_constant_on_Ioc
#print axioms PRA.interval_constant_on_Ioc
#check PRA.three_pulse_budget_decomposition
#print axioms PRA.three_pulse_budget_decomposition
#check PRA.three_pulse_budget_l1
#print axioms PRA.three_pulse_budget_l1
#check PRA.three_pulse_z_budget_exact
#print axioms PRA.three_pulse_z_budget_exact
#check PRA.three_pulse_ball_budget
#print axioms PRA.three_pulse_ball_budget
#check PRA.threshold_gain_expansion
#print axioms PRA.threshold_gain_expansion
#check PRA.near_threshold_local_solution
#print axioms PRA.near_threshold_local_solution
#check PRA.threshold_parameter_smooth
#print axioms PRA.threshold_parameter_smooth
#check PRA.threshold_parameter_derivative
#print axioms PRA.threshold_parameter_derivative
#check PRA.threshold_local_inverse
#print axioms PRA.threshold_local_inverse
#check PRA.positive_stationary_root_unique
#print axioms PRA.positive_stationary_root_unique
#check PRA.near_threshold_optimal_expansions
#print axioms PRA.near_threshold_optimal_expansions
#check PRA.toy_closed_bound_from_paired_remainder
#print axioms PRA.toy_closed_bound_from_paired_remainder
#check PRA.toy_nonzero_repair_condition
#print axioms PRA.toy_nonzero_repair_condition
#check PRA.three_rotation_channel_unitary
#print axioms PRA.three_rotation_channel_unitary
#check PRA.qubit_choi_normalization_agrees
#print axioms PRA.qubit_choi_normalization_agrees
#check PRA.qubit_unitary_choi_agrees
#print axioms PRA.qubit_unitary_choi_agrees
#check PRA.three_rotation_channel_target_loss
#print axioms PRA.three_rotation_channel_target_loss
#check PRA.hamiltonian_trace_antisymmetric
#print axioms PRA.hamiltonian_trace_antisymmetric
#check PRA.normalized_choi_hamiltonian_composition
#print axioms PRA.normalized_choi_hamiltonian_composition
#check PRA.rotation_loss_contDiff
#print axioms PRA.rotation_loss_contDiff
#check PRA.rotation_probability_contDiff
#print axioms PRA.rotation_probability_contDiff
#check PRA.rotation_paired_coefficients
#print axioms PRA.rotation_paired_coefficients
#check PRA.rotation_probability_derivative_coefficients
#print axioms PRA.rotation_probability_derivative_coefficients
#check PRA.rotation_trace_directional_jet
#print axioms PRA.rotation_trace_directional_jet
#check PRA.rotation_loss_directional_jet
#print axioms PRA.rotation_loss_directional_jet
#check PRA.rotation_paired_loss_jet
#print axioms PRA.rotation_paired_loss_jet
#check PRA.rotation_probability_jet
#print axioms PRA.rotation_probability_jet
#check PRA.rotation_paired_loss_derivatives
#print axioms PRA.rotation_paired_loss_derivatives
#check PRA.fourth_direction_correction_smul
#print axioms PRA.fourth_direction_correction_smul
#check PRA.z_correction_scale
#print axioms PRA.z_correction_scale
#check PRA.three_coordinate_l1_ball
#print axioms PRA.three_coordinate_l1_ball
#check PRA.amplified_three_curve_channel
#print axioms PRA.amplified_three_curve_channel
#check PRA.amplified_three_curve_contDiff
#print axioms PRA.amplified_three_curve_contDiff
#check PRA.toy_z_partial_third_bound
#print axioms PRA.toy_z_partial_third_bound
#check PRA.toy_unit_z_fourth_bound
#print axioms PRA.toy_unit_z_fourth_bound
#check PRA.toy_actual_fourth_budget
#print axioms PRA.toy_actual_fourth_budget
#check PRA.toy_actual_paired_remainder
#print axioms PRA.toy_actual_paired_remainder
#check PRA.toy_closed_bound_from_actual_model
#print axioms PRA.toy_closed_bound_from_actual_model
#check PRA.rotation_loss_smooth_all
#print axioms PRA.rotation_loss_smooth_all
#check PRA.rotation_probability_smooth_all
#print axioms PRA.rotation_probability_smooth_all
#check PRA.rotation_loss_iterated_derivative_depolarizing_factor
#print axioms PRA.rotation_loss_iterated_derivative_depolarizing_factor
#check PRA.hermitian_projection_operator_norm_le_one
#print axioms PRA.hermitian_projection_operator_norm_le_one
#check PRA.z_target_projection_hermitian
#print axioms PRA.z_target_projection_hermitian
#check PRA.z_target_projection_idempotent
#print axioms PRA.z_target_projection_idempotent
#check PRA.z_target_derivative_square
#print axioms PRA.z_target_derivative_square
#check PRA.z_target_derivative_operator_norm
#print axioms PRA.z_target_derivative_operator_norm
#check PRA.z_target_derivative_trace_bound
#print axioms PRA.z_target_derivative_trace_bound
#check PRA.qubit_identity_choi_is_bell
#print axioms PRA.qubit_identity_choi_is_bell
#check PRA.z_target_derivative_hamiltonian
#print axioms PRA.z_target_derivative_hamiltonian
#check PRA.three_rotation_z_curve_derivative
#print axioms PRA.three_rotation_z_curve_derivative
#check PRA.rotation_loss_z_partial_identity
#print axioms PRA.rotation_loss_z_partial_identity
#check PRA.matrix_trace_norm_integral
#print axioms PRA.matrix_trace_norm_integral
#check PRA.matrix_hermitian_integral
#print axioms PRA.matrix_hermitian_integral
#check PRA.matrix_traceless_integral
#print axioms PRA.matrix_traceless_integral
#check PRA.matrix_trace_pair_linear_injective
#print axioms PRA.matrix_trace_pair_linear_injective
#check PRA.matrix_trace_image_norm
#print axioms PRA.matrix_trace_image_norm
#check PRA.trace_image_operator_action
#print axioms PRA.trace_image_operator_action
#check PRA.trace_operator_action_bound
#print axioms PRA.trace_operator_action_bound
#check PRA.diamond_choi_action_bound
#print axioms PRA.diamond_choi_action_bound
#check PRA.trigonometric_rotation_zero
#print axioms PRA.trigonometric_rotation_zero
#check PRA.trigonometric_rotation_derivative
#print axioms PRA.trigonometric_rotation_derivative
#check PRA.trigonometric_rotation_unitary
#print axioms PRA.trigonometric_rotation_unitary
#check PRA.indexed_pauli_hermitian
#print axioms PRA.indexed_pauli_hermitian
#check PRA.indexed_pauli_square
#print axioms PRA.indexed_pauli_square
#check PRA.indexed_pauli_skew_square
#print axioms PRA.indexed_pauli_skew_square
#check PRA.indexed_pauli_skew_star
#print axioms PRA.indexed_pauli_skew_star
#check PRA.indexed_pauli_rotation_formula
#print axioms PRA.indexed_pauli_rotation_formula
#check PRA.indexed_pauli_rotation_unitary
#print axioms PRA.indexed_pauli_rotation_unitary
#check PRA.indexed_pauli_rotation_derivative
#print axioms PRA.indexed_pauli_rotation_derivative
#check PRA.indexed_pauli_norm
#print axioms PRA.indexed_pauli_norm
#check PRA.smooth_iterated_derivative_within
#print axioms PRA.smooth_iterated_derivative_within
#check PRA.sine_taylor_nine
#print axioms PRA.sine_taylor_nine
#check PRA.cosine_taylor_eight
#print axioms PRA.cosine_taylor_eight
#check PRA.cosine_quadratic_remainder
#print axioms PRA.cosine_quadratic_remainder
#check PRA.sine_cubic_remainder
#print axioms PRA.sine_cubic_remainder
#check PRA.born_trigonometric_remainder
#print axioms PRA.born_trigonometric_remainder
#check PRA.born_ball_remainder
#print axioms PRA.born_ball_remainder
#check PRA.dephasing_excess_loss
#print axioms PRA.dephasing_excess_loss
#check PRA.opposite_drift_harmed
#print axioms PRA.opposite_drift_harmed
#check PRA.supplemental_probability_derivative
#print axioms PRA.supplemental_probability_derivative
#check PRA.trust_region_gap_identity
#print axioms PRA.trust_region_gap_identity
#check PRA.trust_region_certificate_maximizes
#print axioms PRA.trust_region_certificate_maximizes
#check PRA.trust_region_exact_support
#print axioms PRA.trust_region_exact_support
#check PRA.trust_region_interior_curvature
#print axioms PRA.trust_region_interior_curvature
#check PRA.trust_region_transversal_curvature
#print axioms PRA.trust_region_transversal_curvature
#check PRA.trust_region_boundary_curvature
#print axioms PRA.trust_region_boundary_curvature
#check PRA.trust_region_certificate_at_maximum
#print axioms PRA.trust_region_certificate_at_maximum
#check PRA.trust_region_optimality_iff_certificate
#print axioms PRA.trust_region_optimality_iff_certificate
#check PRA.trust_region_certificate_exists
#print axioms PRA.trust_region_certificate_exists
#check PRA.trust_region_support_exact
#print axioms PRA.trust_region_support_exact
#check PRA.trust_quadratic_hasFDerivAt
#print axioms PRA.trust_quadratic_hasFDerivAt
#check PRA.trust_region_gradient_normal
#print axioms PRA.trust_region_gradient_normal
#check PRA.trust_region_stationary_multiplier
#print axioms PRA.trust_region_stationary_multiplier
#check PRA.two_point_squared_loss
#print axioms PRA.two_point_squared_loss
#check PRA.two_point_density_loss
#print axioms PRA.two_point_density_loss
#check PRA.two_point_integrated_risk
#print axioms PRA.two_point_integrated_risk
#check PRA.two_point_maximum_risk
#print axioms PRA.two_point_maximum_risk
#check PRA.matrix_frobenius_norm_sum
#print axioms PRA.matrix_frobenius_norm_sum
#check PRA.matrix_frobenius_square_trace
#print axioms PRA.matrix_frobenius_square_trace
#check PRA.unitary_left_frobenius_square
#print axioms PRA.unitary_left_frobenius_square
#check PRA.unitary_choi_direction_metric
#print axioms PRA.unitary_choi_direction_metric
#check PRA.gram_scale_of_squared_norm
#print axioms PRA.gram_scale_of_squared_norm
#check PRA.unitary_conjugation_operator_apply
#print axioms PRA.unitary_conjugation_operator_apply
#check PRA.unitary_conjugation_positive
#print axioms PRA.unitary_conjugation_positive
#check PRA.unitary_conjugation_trace
#print axioms PRA.unitary_conjugation_trace
#check PRA.unitary_conjugation_operator_derivative
#print axioms PRA.unitary_conjugation_operator_derivative
#check PRA.normalized_unitary_curve_metric
#print axioms PRA.normalized_unitary_curve_metric
#check PRA.unitary_choi_hermitian
#print axioms PRA.unitary_choi_hermitian
#check PRA.unitary_choi_idempotent
#print axioms PRA.unitary_choi_idempotent
#check PRA.unitary_choi_trace_one
#print axioms PRA.unitary_choi_trace_one
#check PRA.unitary_choi_effect
#print axioms PRA.unitary_choi_effect
#check PRA.evolution_time_cutoff_measure
#print axioms PRA.evolution_time_cutoff_measure
#check PRA.volterra_raw_interval
#print axioms PRA.volterra_raw_interval
#check PRA.volterra_kernel_inside_interval
#print axioms PRA.volterra_kernel_inside_interval
#check PRA.volterra_evolution_analyticAt
#print axioms PRA.volterra_evolution_analyticAt
#check PRA.volterra_endpoint_analyticAt
#print axioms PRA.volterra_endpoint_analyticAt
#check PRA.identity_volterra_powers_summable
#print axioms PRA.identity_volterra_powers_summable
#check PRA.volterra_evolution_fixed_point
#print axioms PRA.volterra_evolution_fixed_point
#check PRA.volterra_evolution_integral_equation
#print axioms PRA.volterra_evolution_integral_equation
#check PRA.volterra_evolution_initial
#print axioms PRA.volterra_evolution_initial
#check PRA.symmetric_volterra_repeated_direction
#print axioms PRA.symmetric_volterra_repeated_direction
#check PRA.symmetric_volterra_repeated_norm
#print axioms PRA.symmetric_volterra_repeated_norm
#check PRA.ordered_volterra_factorial_from_symmetric_bound
#print axioms PRA.ordered_volterra_factorial_from_symmetric_bound
#check PRA.ordered_volterra_path_cons
#print axioms PRA.ordered_volterra_path_cons
#check PRA.ordered_volterra_path_eq_prod
#print axioms PRA.ordered_volterra_path_eq_prod
#check PRA.volterra_path_fixed_point
#print axioms PRA.volterra_path_fixed_point
#check PRA.volterra_path_hasFPowerSeriesAt
#print axioms PRA.volterra_path_hasFPowerSeriesAt
#check PRA.volterra_endpoint_iteratedFDeriv
#print axioms PRA.volterra_endpoint_iteratedFDeriv
#check PRA.ordered_volterra_amplified_hermitian
#print axioms PRA.ordered_volterra_amplified_hermitian
#check PRA.ordered_volterra_amplified_traceless
#print axioms PRA.ordered_volterra_amplified_traceless
#check PRA.backward_forward_volterra_identity
#print axioms PRA.backward_forward_volterra_identity
#check PRA.continuous_endomorphism_one_sided_inverse
#print axioms PRA.continuous_endomorphism_one_sided_inverse
#check PRA.volterra_kernel_bound
#print axioms PRA.volterra_kernel_bound
#check PRA.volterra_kernel_measurable
#print axioms PRA.volterra_kernel_measurable
#check PRA.volterra_kernel_integrable
#print axioms PRA.volterra_kernel_integrable
#check PRA.volterra_raw_continuous
#print axioms PRA.volterra_raw_continuous
#check PRA.volterra_raw_bound
#print axioms PRA.volterra_raw_bound
#check PRA.mapped_volterra_generator_integrable
#print axioms PRA.mapped_volterra_generator_integrable
#check PRA.ordered_volterra_naturality
#print axioms PRA.ordered_volterra_naturality
#check PRA.symmetric_volterra_naturality
#print axioms PRA.symmetric_volterra_naturality
#check PRA.volterra_raw_add
#print axioms PRA.volterra_raw_add
#check PRA.volterra_raw_smul
#print axioms PRA.volterra_raw_smul
#check PRA.volterra_operator_apply
#print axioms PRA.volterra_operator_apply
#check PRA.volterra_operator_norm_bound
#print axioms PRA.volterra_operator_norm_bound
#check PRA.volterra_raw_generator_add
#print axioms PRA.volterra_raw_generator_add
#check PRA.volterra_raw_generator_smul
#print axioms PRA.volterra_raw_generator_smul
#check PRA.volterra_parameter_map_apply
#print axioms PRA.volterra_parameter_map_apply
#check PRA.volterra_kernel_interval_integrable
#print axioms PRA.volterra_kernel_interval_integrable
#check PRA.piecewise_model_volterra_equation
#print axioms PRA.piecewise_model_volterra_equation
#check PRA.scalar_one_volterra_operator
#print axioms PRA.scalar_one_volterra_operator
#check PRA.identity_volterra_power_path
#print axioms PRA.identity_volterra_power_path
#check PRA.identity_volterra_power_norm_factorial
#print axioms PRA.identity_volterra_power_norm_factorial
#check PRA.volterra_operator_pointwise_bound
#print axioms PRA.volterra_operator_pointwise_bound
#check PRA.symmetric_volterra_sharp_budget
#print axioms PRA.symmetric_volterra_sharp_budget
#check PRA.volterra_endpoint_shifted_hasFPowerSeriesAt
#print axioms PRA.volterra_endpoint_shifted_hasFPowerSeriesAt
#check PRA.volterra_endpoint_shifted_iteratedFDeriv
#print axioms PRA.volterra_endpoint_shifted_iteratedFDeriv
#check PRA.remaining_direction_index_injective
#print axioms PRA.remaining_direction_index_injective
#check PRA.remaining_direction_index_ne
#print axioms PRA.remaining_direction_index_ne
#check PRA.prod_remaining_directions
#print axioms PRA.prod_remaining_directions
#check PRA.symmetric_volterra_zero
#print axioms PRA.symmetric_volterra_zero
#check PRA.symmetric_volterra_succ
#print axioms PRA.symmetric_volterra_succ
#check PRA.volterra_evolution_integrand_integrable
#print axioms PRA.volterra_evolution_integrand_integrable
#check PRA.volterra_evolution_time_derivative
#print axioms PRA.volterra_evolution_time_derivative
#check PRA.volterra_evolution_piecewise_time_derivative
#print axioms PRA.volterra_evolution_piecewise_time_derivative
