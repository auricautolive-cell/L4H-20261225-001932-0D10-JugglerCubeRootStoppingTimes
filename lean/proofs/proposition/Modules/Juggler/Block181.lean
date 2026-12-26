import Juggler.Descent

namespace Juggler.Block181

private theorem checked1 : oddBlock 11 1482753 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1484801 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1486849 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1488897 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1482753 ≤ i) (hi : i < 1490945) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1486849
  ·
    by_cases cut1_2 : i < 1484801
    ·
      exact oddBlockSound 11 1482753 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1484801 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1488897
    ·
      exact oddBlockSound 11 1486849 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1488897 checked4 i (by omega) (by omega)

end Juggler.Block181
