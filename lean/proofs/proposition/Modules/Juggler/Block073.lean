import Juggler.Descent

namespace Juggler.Block073

private theorem checked1 : oddBlock 11 598017 = true := by decide +kernel
private theorem checked2 : oddBlock 11 600065 = true := by decide +kernel
private theorem checked3 : oddBlock 11 602113 = true := by decide +kernel
private theorem checked4 : oddBlock 11 604161 = true := by decide +kernel

theorem covered (i : Nat) (lo : 598017 ≤ i) (hi : i < 606209) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 602113
  ·
    by_cases cut1_2 : i < 600065
    ·
      exact oddBlockSound 11 598017 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 600065 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 604161
    ·
      exact oddBlockSound 11 602113 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 604161 checked4 i (by omega) (by omega)

end Juggler.Block073
