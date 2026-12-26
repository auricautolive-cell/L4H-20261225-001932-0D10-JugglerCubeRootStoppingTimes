import Juggler.Descent

namespace Juggler.Block219

private theorem checked1 : oddBlock 11 1794049 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1796097 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1798145 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1800193 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1794049 ≤ i) (hi : i < 1802241) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1798145
  ·
    by_cases cut1_2 : i < 1796097
    ·
      exact oddBlockSound 11 1794049 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1796097 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1800193
    ·
      exact oddBlockSound 11 1798145 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1800193 checked4 i (by omega) (by omega)

end Juggler.Block219
