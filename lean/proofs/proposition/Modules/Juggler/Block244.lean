import Juggler.Descent

namespace Juggler.Block244

private theorem checked1 : oddBlock 11 1998849 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2000897 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2002945 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2004993 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1998849 ≤ i) (hi : i < 2007041) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2002945
  ·
    by_cases cut1_2 : i < 2000897
    ·
      exact oddBlockSound 11 1998849 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2000897 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2004993
    ·
      exact oddBlockSound 11 2002945 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2004993 checked4 i (by omega) (by omega)

end Juggler.Block244
