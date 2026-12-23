import Personal.AnalyticEndpoints

set_option maxHeartbeats 2000000

theorem ZetaNonvanishingOnOne : (∀ s : _root_.Complex, _root_.Complex.re s = 1 → s ≠ 1 → _root_.riemannZeta s ≠ 0) :=
(EnePaper.Personal.nonvanishingOnOne)
