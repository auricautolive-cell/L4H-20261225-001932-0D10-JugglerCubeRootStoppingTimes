import Juggler.Descent

namespace Juggler.Block254

private theorem checked1 : oddBlock 11 2080769 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2082817 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2084865 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2086913 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2080769 ≤ i) (hi : i < 2088961) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2084865
  ·
    by_cases cut1_2 : i < 2082817
    ·
      exact oddBlockSound 11 2080769 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2082817 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2086913
    ·
      exact oddBlockSound 11 2084865 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2086913 checked4 i (by omega) (by omega)

end Juggler.Block254
