import LvmParams
namespace Lvm.CMain
def stage:String := "S2GM"
abbrev nu20:Nat:=23
abbrev nuRec20:Nat:=19
abbrev dOff20:Nat:=0
abbrev tOff20:Nat:=4194304
abbrev ksOff20:Nat:=5242880
abbrev sOff20:Nat:=5767168
abbrev xOff20:Nat:=5774848
abbrev ksY2Off20:Nat:=6053888
abbrev freeLo20:Nat:=6144000
abbrev nu20s:Nat:=22
abbrev smallLogN20:Nat:=18
abbrev dOff20s:Nat:=0
abbrev tOff20s:Nat:=1048576
abbrev ksOff20s:Nat:=2097152
abbrev sOff20s:Nat:=2621440
abbrev xOff20s:Nat:=2629120
abbrev ksY2Off20s:Nat:=2908160
abbrev freeLo20s:Nat:=2998272
abbrev nu8:Nat:=23
abbrev nuRec8:Nat:=19
abbrev dOff8:Nat:=0
abbrev tOff8:Nat:=4194304
abbrev ksOff8:Nat:=5242880
abbrev sOff8:Nat:=6291456
abbrev xOff8:Nat:=6306816
abbrev ksY2Off8:Nat:=6586368
abbrev freeLo8:Nat:=6766592
abbrev sOffU20:Nat:=5242880
abbrev xOffU20:Nat:=5250560
abbrev yOffU20:Nat:=5767168
abbrev freeLoU20:Nat:=5971968
abbrev occEndU20:Nat:=6029312
abbrev sOffU20s:Nat:=2097152
abbrev xOffU20s:Nat:=2104832
abbrev yOffU20s:Nat:=2621440
abbrev freeLoU20s:Nat:=2826240
theorem factsU20:tOff20 + 2 ^ 20=sOffU20∧sOffU20 % 2 ^ 19=0∧xOffU20=sOffU20 + 7680 ∧
    xOffU20 % 2 ^ 9=0∧sOffU20 + 2 ^ 19=yOffU20∧yOffU20 % 2 ^ 18=0 ∧
    freeLoU20=yOffU20 + 25 * 2 ^ 13∧freeLoU20≤occEndU20∧occEndU20=46 * 2 ^ 17 ∧
    sOffU20 - sOffU20s=3 * 2 ^ 20∧xOffU20 - xOffU20s=3 * 2 ^ 20∧yOffU20 - yOffU20s=3 * 2 ^ 20 ∧
    freeLoU20 - freeLoU20s=3 * 2 ^ 20∧tOff20 - tOff20s=3 * 2 ^ 20 ∧
    tOff20s + 2 ^ 20=sOffU20s∧freeLoU20s≤2 ^ nu20s ∧
    freeLoU20 % 2 ^ 20=freeLoU20s % 2 ^ 20:=by
  decide +kernel
theorem facts20s:dOff20s % 2 ^ 20=0∧dOff20s + 2 ^ 20≤tOff20s ∧
    tOff20s % 2 ^ 20=0∧tOff20s + 2 ^ 20≤ksOff20s ∧
    ksOff20s % 2 ^ 19=0∧ksOff20s + 2 ^ 19≤sOff20s ∧
    sOff20s % 2 ^ 19=0∧xOff20s=sOff20s + 7680∧xOff20s % 2 ^ 9=0 ∧
    sOff20s + 17 * 2 ^ 14 + 2 ^ 10≤ksY2Off20s∧ksY2Off20s % 2 ^ 13=0 ∧
    ksY2Off20s + 11 * 2 ^ 13≤freeLo20s∧freeLo20s≤sOff20s + 2 ^ 19 ∧
    sOff20s + 2 ^ 19≤2 ^ nu20s ∧
    nu20s + 1=nu20 ∧
    freeLo20 % 2 ^ 20=freeLo20s % 2 ^ 20:=by
  decide +kernel
theorem facts20:P20.nuMain=nu20 ∧
    P20.nuRec=nuRec20 ∧
    dOff20 % 2 ^ 22=0∧dOff20 + 2 ^ 22≤tOff20 ∧
    tOff20 % 2 ^ 20=0∧tOff20 + 2 ^ 20≤ksOff20 ∧
    ksOff20 % 2 ^ 19=0∧ksOff20 + 2 ^ 19≤sOff20 ∧
    sOff20 % 2 ^ 19=0∧xOff20=sOff20 + 7680∧xOff20 % 2 ^ 9=0 ∧
    sOff20 + 17 * 2 ^ 14 + 2 ^ 10≤ksY2Off20∧ksY2Off20 % 2 ^ 13=0 ∧
    ksY2Off20 + 11 * 2 ^ 13≤freeLo20∧freeLo20≤sOff20 + 2 ^ 19 ∧
    sOff20 + 2 ^ 19≤2 ^ nu20:=by
  decide +kernel
theorem facts8:P8.nuMain=nu8 ∧
    P8.nuRec=nuRec8 ∧
    dOff8 % 2 ^ 11=0∧dOff8 + 2 ^ 11≤tOff8 ∧
    tOff8 % 2 ^ 20=0∧tOff8 + 2 ^ 20≤ksOff8 ∧
    ksOff8 % 2 ^ 20=0∧ksOff8 + 2 ^ 20≤sOff8 ∧
    sOff8 % 2 ^ 19=0∧xOff8=sOff8 + 15360∧xOff8 % 2 ^ 10=0 ∧
    sOff8 + 17 * 2 ^ 14 + 2 ^ 10≤ksY2Off8∧ksY2Off8 % 2 ^ 14=0 ∧
    ksY2Off8 + 11 * 2 ^ 14≤freeLo8∧freeLo8≤sOff8 + 2 ^ 19 ∧
    sOff8 + 2 ^ 19≤2 ^ nu8:=by
  decide +kernel
end Lvm.CMain
