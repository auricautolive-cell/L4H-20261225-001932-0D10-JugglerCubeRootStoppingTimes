import Juggler.Descent

namespace Juggler.Block421

private theorem checked1 : oddBlock 11 3448833 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3450881 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3452929 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3454977 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3448833 ≤ i) (hi : i < 3457025) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3452929
  ·
    by_cases cut1_2 : i < 3450881
    ·
      exact oddBlockSound 11 3448833 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3450881 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3454977
    ·
      exact oddBlockSound 11 3452929 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3454977 checked4 i (by omega) (by omega)

end Juggler.Block421
