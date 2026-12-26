import Juggler.Descent

namespace Juggler.Block256

private theorem checked1 : oddBlock 11 2097153 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2099201 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2101249 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2103297 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2097153 ≤ i) (hi : i < 2105345) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2101249
  ·
    by_cases cut1_2 : i < 2099201
    ·
      exact oddBlockSound 11 2097153 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2099201 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2103297
    ·
      exact oddBlockSound 11 2101249 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2103297 checked4 i (by omega) (by omega)

end Juggler.Block256
