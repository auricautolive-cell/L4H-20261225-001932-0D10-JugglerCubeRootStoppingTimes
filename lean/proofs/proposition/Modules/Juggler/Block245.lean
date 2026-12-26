import Juggler.Descent

namespace Juggler.Block245

private theorem checked1 : oddBlock 11 2007041 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2009089 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2011137 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2013185 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2007041 ≤ i) (hi : i < 2015233) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2011137
  ·
    by_cases cut1_2 : i < 2009089
    ·
      exact oddBlockSound 11 2007041 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2009089 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2013185
    ·
      exact oddBlockSound 11 2011137 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2013185 checked4 i (by omega) (by omega)

end Juggler.Block245
