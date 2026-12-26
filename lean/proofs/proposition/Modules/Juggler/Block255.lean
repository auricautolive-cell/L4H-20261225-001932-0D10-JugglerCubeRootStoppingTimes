import Juggler.Descent

namespace Juggler.Block255

private theorem checked1 : oddBlock 11 2088961 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2091009 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2093057 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2095105 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2088961 ≤ i) (hi : i < 2097153) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2093057
  ·
    by_cases cut1_2 : i < 2091009
    ·
      exact oddBlockSound 11 2088961 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2091009 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2095105
    ·
      exact oddBlockSound 11 2093057 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2095105 checked4 i (by omega) (by omega)

end Juggler.Block255
