import Juggler.Descent

namespace Juggler.Block349

private theorem checked1 : oddBlock 11 2859009 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2861057 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2863105 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2865153 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2859009 ≤ i) (hi : i < 2867201) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2863105
  ·
    by_cases cut1_2 : i < 2861057
    ·
      exact oddBlockSound 11 2859009 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2861057 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2865153
    ·
      exact oddBlockSound 11 2863105 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2865153 checked4 i (by omega) (by omega)

end Juggler.Block349
