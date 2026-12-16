use primitives::field::{F128, F64};
use primitives::multilinear::eq_table;
use r3core::claim::PClaim;
use r3typed::circuit::{Circuit, Src, eq_bits};

const ROWS: usize = 1 << 16;
/// The first zero half-slot (`fs6::sub32_l0::PB_L0_ZERO_MASK`: half-slots `ZERO_FROM .. 42` hold nothing and are not
/// sent). For the five-word mask this is half-slot 37.
const ZERO_FROM: usize = 42 - fs6::sub32_l0::PB_L0_ZERO_WORDS;
const HALVES: [usize; 8] = [1, 2, 3, 4, 5, 10, 11, 12];
/// Each move gives a source word, target word and word count for one copy's result pages.
/// Lean's `Lvm6NodeBView.comMoves0/1` use units of 64 words. Each move is a maximal
/// aligned run and one piece of Lean's `splitComB`. Targets: half-slots `32 .. ZERO_FROM`, the tails of half-slots 28
/// and 29, the virtual-`Y` cells, the duplicated rows and the stream tails (`page_cell_free`); half-slots
/// `ZERO_FROM .. 42` stay empty.
/// An unmapped page contributes through the bit plane alone. Placement requires bit-valued words in a plane
/// half-slot and zeros elsewhere. Pages of one share class (`SHARE_CLASS`) may have one target (`place` asserts
/// that every later page equals what the first one wrote).
const MOVES: [&[(usize, usize, usize)]; 2] = [
    &[
        (0, 1843200, 8192),
        (8192, 2018304, 1024),
        (9216, 65408, 64),
        (9280, 1846336, 64),
        (9344, 1846400, 128),
        (9472, 1846528, 256),
        (9728, 1846784, 512),
        (10240, 2083840, 1024),
        (11264, 1641344, 64),
        (11328, 1848384, 64),
        (11392, 1848448, 128),
        (11520, 1848576, 256),
        (11776, 1848832, 512),
        (12288, 7680, 512),
        (12800, 15872, 512),
        (13312, 1645440, 64),
        (13376, 1850432, 64),
        (13440, 1850496, 128),
        (13568, 1850624, 256),
        (13824, 1850880, 512),
        (24576, 1941504, 8192),
        (32768, 1937408, 4096),
        (36864, 2019328, 4096),
        (41472, 24064, 512),
        (41984, 32256, 512),
        (43008, 40448, 512),
        (43520, 48640, 512),
        (44544, 56832, 512),
        (45056, 73216, 512),
        (46080, 81408, 512),
        (46592, 89600, 512),
        (47872, 65024, 256),
        (48128, 1640960, 256),
        (48640, 97792, 512),
        (49408, 1645056, 256),
        (49664, 1649152, 256),
        (50176, 105984, 512),
        (50944, 1653248, 256),
        (51200, 1638400, 2048),
        (53248, 2023424, 4096),
        (57344, 114176, 512),
        (57856, 122368, 512),
        (58368, 130560, 512),
        (59648, 1657344, 256),
        (59904, 1661440, 256),
        (60416, 138752, 512),
        (61184, 1665536, 256),
        (61440, 1669632, 256),
        (61952, 146944, 512),
        (62464, 65280, 128),
        (62784, 1649536, 64),
        (62976, 1641216, 128),
        (63232, 1673728, 256),
        (63616, 1645312, 128),
        (63744, 1677824, 256),
        (64000, 155136, 512),
        (65536, 163328, 512),
        (66048, 1681920, 256),
        (67584, 171520, 512),
        (68096, 1686016, 256),
        (68352, 1649408, 128),
        (77952, 1653504, 128),
        (78080, 1657600, 128),
        (78336, 1690112, 256),
        (78720, 1661696, 128),
        (78848, 179712, 512),
        (79360, 187904, 512),
        (79872, 196096, 512),
        (80384, 1665792, 128),
        (80640, 1694208, 256),
        (81024, 1669888, 128),
        (81152, 1673984, 128),
        (81408, 1698304, 256),
        (81792, 1678080, 128),
        (81920, 1642496, 2048),
        (83968, 204288, 512),
        (84480, 212480, 512),
        (84992, 220672, 512),
        (85504, 1682176, 128),
        (85760, 1702400, 256),
        (86144, 1686272, 128),
        (86272, 1690368, 128),
        (86528, 1706496, 256),
        (86912, 1694464, 128),
        (87232, 1653632, 64),
        (87424, 1657728, 64),
        (87552, 228864, 512),
        (88064, 1646592, 2048),
        (90112, 1650688, 2048),
        (92160, 237056, 512),
        (92736, 1661824, 64),
        (92800, 1698560, 128),
        (92928, 1665920, 64),
        (93056, 1702656, 128),
        (93184, 245248, 512),
        (96256, 253440, 512),
        (97280, 261632, 512),
        (98304, 269824, 512),
        (99328, 278016, 512),
        (102464, 1670016, 64),
        (102528, 1674112, 64),
        (102656, 1706752, 128),
        (102848, 1678208, 64),
        (102912, 286208, 512),
        (103424, 294400, 512),
        (103936, 302592, 512),
        (104448, 310784, 512),
        (104960, 318976, 512),
        (105536, 1682304, 64),
        (105600, 1686400, 64),
        (105728, 1710848, 128),
        (105920, 1690496, 64),
        (105984, 1694592, 64),
        (106112, 1714944, 128),
        (106304, 1698688, 64),
        (106368, 1719040, 128),
        (106496, 1654784, 2048),
        (109568, 327168, 512),
        (110080, 335360, 512),
        (110592, 1710592, 256),
        (111616, 343552, 512),
        (112128, 351744, 512),
        (112640, 359936, 512),
        (113152, 368128, 512),
        (113664, 376320, 512),
        (114432, 1714688, 256),
        (114688, 384512, 512),
        (115200, 1723136, 128),
        (115456, 1727232, 128),
        (115712, 392704, 512),
        (116224, 1731328, 128),
        (356352, 2084864, 4096),
        (360448, 1867776, 32768),
        (393216, 2359296, 65536),
        (458752, 1851392, 16384),
        (475136, 2088960, 4096),
        (479232, 1658880, 2048),
        (481280, 1662976, 2048),
        (483328, 400896, 512),
        (483840, 409088, 512),
        (484352, 417280, 512),
        (484864, 1718784, 256),
        (485120, 1702784, 64),
        (485376, 425472, 512),
        (485888, 433664, 512),
        (486400, 441856, 512),
        (486912, 1735424, 128),
        (489408, 1706880, 64),
        (489472, 1667072, 2048),
        (491520, 1671168, 2048),
        (493568, 1675264, 2048),
        (495616, 450048, 512),
        (496128, 458240, 512),
        (496640, 1722880, 256),
        (496896, 1710976, 64),
        (503552, 1726976, 256),
        (503808, 1679360, 2048),
        (505856, 1683456, 2048),
        (507904, 1949696, 16384),
        (524288, 466432, 512),
        (524800, 1739520, 128),
        (524928, 1715072, 64),
        (528512, 1743616, 128),
        (528640, 1731072, 256),
        (528896, 474624, 512),
        (529408, 482816, 512),
        (529920, 491008, 512),
        (530432, 1687552, 2048),
        (532480, 1691648, 2048),
        (534528, 1695744, 2048),
        (536576, 1699840, 2048),
        (538624, 1735168, 256),
        (538880, 1747712, 128),
        (541504, 1719168, 64),
        (541568, 1751808, 128),
        (541696, 499200, 512),
        (542208, 507392, 512),
        (542720, 1703936, 2048),
        (544768, 1708032, 2048),
        (546816, 1712128, 2048),
        (548864, 1716224, 2048),
        (550912, 1720320, 2048),
        (552960, 1724416, 2048),
        (555008, 1728512, 2048),
        (557056, 2162688, 32768),
        (589824, 2195456, 32768),
        (622592, 2326528, 16384),
        (638976, 1732608, 2048),
        (641024, 1739264, 256),
        (641280, 1755904, 128),
        (644032, 1723264, 64),
        (644096, 515584, 512),
        (644608, 523776, 512),
        (645120, 531968, 512),
        (645632, 540160, 512),
        (646144, 1743360, 256),
        (647168, 1736704, 2048),
        (649216, 548352, 512),
        (649728, 556544, 512),
        (651264, 1760000, 128),
        (651520, 1764096, 128),
        (651776, 1768192, 128),
        (652288, 1772288, 128),
        (652544, 1727360, 64),
        (652800, 1731456, 64),
        (851968, 1740800, 2048),
        (854016, 1744896, 2048),
        (856064, 564736, 512),
        (856576, 1747456, 256),
        (860160, 572928, 512),
        (860672, 1751552, 256),
        (860928, 1776384, 128),
        (861696, 581120, 512),
        (862208, 1735552, 64),
        (862720, 589312, 512),
        (863232, 597504, 512),
        (863744, 605696, 512),
        (864256, 1739648, 64),
        (868352, 613888, 512),
        (868864, 622080, 512),
        (869376, 630272, 512),
        (869888, 1780480, 128),
        (872448, 638464, 512),
        (872960, 1755648, 256),
        (873216, 1784576, 128),
        (873472, 646656, 512),
        (873984, 1788672, 128),
        (876544, 654848, 512),
        (877056, 1792768, 128),
    ],
    &[
        (0, 1843200, 8192),
        (8192, 2018304, 1024),
        (9216, 65408, 64),
        (9280, 1846336, 64),
        (9344, 1846400, 128),
        (9472, 1846528, 256),
        (9728, 1846784, 512),
        (10240, 2083840, 1024),
        (11264, 1641344, 64),
        (11328, 1848384, 64),
        (11392, 1848448, 128),
        (11520, 1848576, 256),
        (11776, 1848832, 512),
        (12288, 7680, 512),
        (12800, 15872, 512),
        (13312, 1645440, 64),
        (13376, 1850432, 64),
        (13440, 1850496, 128),
        (13568, 1850624, 256),
        (13824, 1850880, 512),
        (24576, 1748992, 2048),
        (26624, 1753088, 2048),
        (28672, 1757184, 2048),
        (30720, 1761280, 2048),
        (32768, 1765376, 2048),
        (34816, 1769472, 2048),
        (36864, 1773568, 2048),
        (38912, 1777664, 2048),
        (41472, 663040, 512),
        (41984, 671232, 512),
        (43008, 679424, 512),
        (43520, 687616, 512),
        (44544, 695808, 512),
        (45056, 704000, 512),
        (46080, 712192, 512),
        (46592, 720384, 512),
        (47872, 1759744, 256),
        (48128, 1763840, 256),
        (48640, 728576, 512),
        (49408, 1767936, 256),
        (49664, 1772032, 256),
        (50176, 736768, 512),
        (50944, 1776128, 256),
        (51200, 1781760, 2048),
        (53248, 1785856, 2048),
        (55296, 1789952, 2048),
        (57344, 744960, 512),
        (57856, 753152, 512),
        (58368, 761344, 512),
        (59648, 1780224, 256),
        (59904, 1784320, 256),
        (60416, 769536, 512),
        (61184, 1788416, 256),
        (61440, 1792512, 256),
        (61952, 777728, 512),
        (62464, 65280, 128),
        (62784, 1743744, 64),
        (62976, 1796864, 128),
        (63232, 1796608, 256),
        (63616, 1645312, 128),
        (63744, 1800704, 256),
        (64000, 785920, 512),
        (65536, 794112, 512),
        (66048, 1804800, 256),
        (67584, 171520, 128),
        (67712, 1800960, 128),
        (67840, 1808896, 256),
        (68096, 1812992, 256),
        (68352, 1805056, 128),
        (77952, 1809152, 128),
        (78080, 1813248, 128),
        (78336, 1817088, 256),
        (78720, 1817344, 128),
        (78848, 802304, 512),
        (79360, 810496, 512),
        (79872, 818688, 512),
        (80384, 1821440, 128),
        (80640, 1821184, 256),
        (81024, 1825536, 128),
        (81152, 1829632, 128),
        (81408, 1825280, 256),
        (81792, 1833728, 128),
        (81920, 1794048, 2048),
        (83968, 826880, 512),
        (84480, 835072, 512),
        (84992, 843264, 512),
        (85504, 1837824, 128),
        (85760, 1829376, 256),
        (86144, 1841920, 128),
        (86272, 1832960, 128),
        (86528, 1833472, 256),
        (86912, 1833088, 128),
        (87232, 1747840, 64),
        (87424, 1657728, 64),
        (87552, 851456, 512),
        (88064, 1798144, 2048),
        (90112, 1802240, 2048),
        (92160, 859648, 512),
        (92736, 1661824, 64),
        (92800, 1833216, 128),
        (92928, 1751936, 64),
        (93056, 1833344, 128),
        (93184, 245248, 512),
        (96256, 253440, 512),
        (97280, 261632, 512),
        (98304, 269824, 512),
        (99328, 278016, 512),
        (102464, 1756032, 64),
        (102528, 1760128, 64),
        (102656, 1834496, 128),
        (102848, 1764224, 64),
        (102912, 867840, 512),
        (103424, 876032, 512),
        (103936, 884224, 512),
        (104448, 892416, 512),
        (104960, 900608, 512),
        (105536, 1768320, 64),
        (105600, 1772416, 64),
        (105728, 1834624, 128),
        (105920, 1776512, 64),
        (105984, 1780608, 64),
        (106112, 1834752, 128),
        (106304, 1784704, 64),
        (106368, 1834880, 128),
        (106496, 1806336, 2048),
        (109568, 908800, 512),
        (110080, 916992, 512),
        (110592, 1710592, 256),
        (111616, 925184, 512),
        (112128, 933376, 512),
        (112640, 941568, 512),
        (113152, 949760, 512),
        (113664, 957952, 512),
        (114432, 1714688, 256),
        (114688, 384512, 512),
        (115200, 1788800, 64),
        (115264, 1723200, 64),
        (115456, 1727232, 128),
        (115712, 392704, 256),
        (115968, 392960, 128),
        (116096, 1837056, 128),
        (116224, 1837184, 128),
        (356352, 1810432, 2048),
        (358400, 1814528, 2048),
        (360448, 2228224, 32768),
        (393216, 2097152, 65536),
        (458752, 2342912, 16384),
        (475136, 1818624, 2048),
        (477184, 1822720, 2048),
        (479232, 1826816, 2048),
        (481280, 1830912, 2048),
        (483328, 966144, 512),
        (483840, 974336, 512),
        (484352, 982528, 512),
        (484864, 1837568, 256),
        (485120, 1792896, 64),
        (485376, 990720, 512),
        (485888, 998912, 512),
        (486400, 1841664, 256),
        (486656, 1796992, 64),
        (486720, 442176, 64),
        (486784, 442240, 128),
        (486912, 1735424, 128),
        (489408, 1801088, 64),
        (489472, 1835008, 2048),
        (491520, 1839104, 2048),
        (493568, 1935360, 2048),
        (495616, 1007104, 512),
        (496128, 1015296, 512),
        (496640, 1820672, 256),
        (496896, 1805184, 64),
        (503552, 1820928, 256),
        (503808, 2027520, 2048),
        (505856, 2093056, 2048),
        (507904, 1023488, 512),
        (508416, 1031680, 512),
        (508928, 1039872, 512),
        (509440, 1048064, 512),
        (509952, 1056256, 512),
        (510464, 1064448, 512),
        (510976, 1072640, 512),
        (511488, 1080832, 512),
        (512000, 1089024, 512),
        (512512, 1097216, 512),
        (513024, 1105408, 512),
        (513536, 1113600, 512),
        (514048, 1121792, 512),
        (514560, 1129984, 512),
        (515072, 1138176, 512),
        (515584, 1146368, 512),
        (516096, 1154560, 512),
        (516608, 1162752, 512),
        (517120, 1170944, 512),
        (517632, 1179136, 512),
        (518144, 1187328, 512),
        (518656, 1195520, 512),
        (519168, 1203712, 512),
        (519680, 1211904, 512),
        (520192, 1220096, 512),
        (520704, 1228288, 512),
        (521216, 1236480, 512),
        (521728, 1244672, 512),
        (522240, 1252864, 512),
        (522752, 1261056, 512),
        (523264, 1269248, 512),
        (523776, 1277440, 512),
        (524288, 1285632, 512),
        (524800, 1837312, 128),
        (524928, 1809280, 64),
        (528512, 1837440, 128),
        (528640, 1824768, 256),
        (528896, 1293824, 512),
        (529408, 1302016, 512),
        (529920, 1310208, 512),
        (530432, 1318400, 512),
        (530944, 1326592, 512),
        (531456, 1334784, 512),
        (531968, 1342976, 512),
        (532480, 1351168, 512),
        (532992, 1359360, 512),
        (533504, 1367552, 512),
        (534016, 1375744, 512),
        (534528, 1383936, 512),
        (535040, 1392128, 512),
        (535552, 1400320, 512),
        (536064, 1408512, 512),
        (536576, 1416704, 512),
        (537088, 1424896, 512),
        (537600, 1433088, 512),
        (538112, 1441280, 512),
        (538624, 1825024, 256),
        (538880, 1841152, 128),
        (541504, 1813376, 64),
        (541568, 1841280, 128),
        (541696, 1449472, 512),
        (542208, 1457664, 512),
        (542720, 1465856, 512),
        (543232, 1474048, 512),
        (543744, 1482240, 512),
        (544256, 1490432, 512),
        (544768, 1498624, 512),
        (545280, 1506816, 512),
        (545792, 1515008, 512),
        (546304, 1523200, 512),
        (546816, 1531392, 512),
        (547328, 1539584, 512),
        (547840, 1547776, 512),
        (548352, 1555968, 512),
        (548864, 1564160, 512),
        (549376, 1572352, 512),
        (549888, 1580544, 512),
        (550400, 1588736, 512),
        (550912, 1596928, 512),
        (551424, 1605120, 512),
        (551936, 1613312, 512),
        (552448, 1621504, 512),
        (552960, 1629696, 512),
        (553472, 1637888, 512),
        (553984, 1640448, 512),
        (554496, 1644544, 512),
        (555008, 1646080, 512),
        (555520, 1648640, 512),
        (556032, 1652736, 512),
        (556544, 1654272, 512),
        (557056, 2260992, 32768),
        (589824, 2293760, 32768),
        (622592, 1656832, 512),
        (623104, 1660928, 512),
        (623616, 1662464, 512),
        (624128, 1665024, 512),
        (624640, 1669120, 512),
        (625152, 1670656, 512),
        (625664, 1673216, 512),
        (626176, 1677312, 512),
        (626688, 1678848, 512),
        (627200, 1681408, 512),
        (627712, 1685504, 512),
        (628224, 1687040, 512),
        (628736, 1689600, 512),
        (629248, 1693696, 512),
        (629760, 1695232, 512),
        (630272, 1697792, 512),
        (630784, 1701888, 512),
        (631296, 1703424, 512),
        (631808, 1705984, 512),
        (632320, 1710080, 512),
        (632832, 1711616, 512),
        (633344, 1714176, 512),
        (633856, 1718272, 512),
        (634368, 1719808, 512),
        (634880, 1722368, 512),
        (635392, 1726464, 512),
        (635904, 1728000, 512),
        (636416, 1730560, 512),
        (636928, 1734656, 512),
        (637440, 1736192, 512),
        (637952, 1738752, 512),
        (638464, 1742848, 512),
        (638976, 1744384, 512),
        (639488, 1746944, 512),
        (640000, 1751040, 512),
        (640512, 1752576, 512),
        (641024, 1826304, 256),
        (641280, 1841408, 128),
        (644032, 1817472, 64),
        (644096, 1755136, 512),
        (644608, 1759232, 512),
        (645120, 1760768, 512),
        (645632, 1763328, 512),
        (646144, 1826560, 256),
        (647168, 1767424, 512),
        (647680, 1768960, 512),
        (648192, 1771520, 512),
        (648704, 1775616, 512),
        (649216, 1777152, 512),
        (649728, 1779712, 512),
        (651264, 1841536, 128),
        (651520, 1842688, 128),
        (651776, 1842816, 128),
        (652288, 1842944, 128),
        (652544, 1821568, 64),
        (652800, 1825664, 64),
        (851968, 1783808, 512),
        (852480, 1785344, 512),
        (852992, 1787904, 512),
        (853504, 1792000, 512),
        (854016, 1793536, 512),
        (854528, 1796096, 512),
        (855040, 1800192, 512),
        (855552, 1801728, 512),
        (856064, 1804288, 512),
        (856576, 1828864, 256),
        (860160, 572928, 512),
        (860672, 1751552, 256),
        (860928, 1776384, 128),
        (861696, 581120, 512),
        (862208, 1735552, 64),
        (862720, 589312, 512),
        (863232, 597504, 512),
        (863744, 605696, 512),
        (864256, 1739648, 64),
        (868352, 1808384, 512),
        (868864, 1809920, 512),
        (869376, 1812480, 512),
        (869888, 1843072, 128),
        (872448, 1816576, 512),
        (872960, 1829120, 256),
        (873216, 1829760, 64),
        (873280, 1833856, 64),
        (873472, 1818112, 512),
        (873984, 1837952, 64),
        (874048, 1842048, 64),
        (876544, 654848, 512),
        (877056, 1792768, 128),
    ],
];

/// Sharing classes of the actual source pages in `MOVES`. Each copy lists
/// `(first source page, pages, class)` for the source pages whose destination another source page takes too.
/// Class 0: a pair, the page equals the other copy's page of the same index (a constant page, a page computed
/// from inputs both copies share, or a zero page). Class `g > 0`: the pages of constant group `g`, all equal.
const SHARE_CLASS: [&[(usize, usize, usize)]; 2] = [
    &[
        (0, 49, 0),
        (49, 15, 1),
        (64, 17, 0),
        (81, 15, 2),
        (96, 17, 0),
        (113, 15, 3),
        (128, 17, 0),
        (145, 15, 1),
        (160, 17, 0),
        (177, 15, 2),
        (192, 17, 0),
        (209, 15, 3),
        (976, 2, 0),
        (994, 2, 0),
        (1056, 2, 0),
        (1366, 1, 0),
        (1449, 1, 0),
        (1456, 8, 0),
        (1504, 8, 0),
        (1520, 8, 0),
        (1536, 8, 0),
        (1552, 8, 0),
        (1728, 4, 0),
        (1788, 12, 0),
        (1801, 1, 0),
        (1804, 2, 0),
        (1808, 6, 0),
        (7605, 5, 0),
        (13440, 14, 0),
        (13464, 9, 0),
        (13480, 25, 0),
        (13696, 10, 0),
    ],
    &[
        (0, 49, 0),
        (49, 15, 1),
        (64, 17, 0),
        (81, 15, 2),
        (96, 17, 0),
        (113, 15, 3),
        (128, 17, 0),
        (145, 15, 1),
        (160, 17, 0),
        (177, 15, 2),
        (192, 17, 0),
        (209, 15, 3),
        (976, 2, 0),
        (994, 2, 0),
        (1056, 2, 0),
        (1366, 1, 0),
        (1449, 1, 0),
        (1456, 8, 0),
        (1504, 8, 0),
        (1520, 8, 0),
        (1536, 8, 0),
        (1552, 8, 0),
        (1728, 4, 0),
        (1788, 12, 0),
        (1801, 1, 0),
        (1804, 2, 0),
        (1808, 6, 0),
        (7605, 5, 0),
        (13440, 14, 0),
        (13464, 9, 0),
        (13480, 25, 0),
        (13696, 10, 0),
    ],
];

/// Whether stack word `a` may take a `com` page: a `Y` cell of a virtual row (Y1: `x mod 2^12 < Y_VIRT`), a
/// duplicated cell (D2: `layout::b::dup_cell`, rows `7680 … 8191` of the `SP` and `Y` sub-slots), the free tails of
/// half-slots 28 and 29 (after `Y` and after `X`), a stream tail (stage 3: `layout::b::stream_tail`), or half-slots
/// `32 .. ZERO_FROM`. Everything else below half-slot 42 is live (`SP`, stored `Y` rows, `X`, the two streams'
/// messages and signatures) or must stay zero (half-slots `ZERO_FROM .. 42`).
fn page_cell_free(a: usize) -> bool {
    use r3core::layout::b;
    let (y0, y1) = (b::SP.y_idx(0, 0), b::SP.y_idx(0, 25));
    let (x0, x1) = (b::SP.x_idx(0, 0), b::SP.x_idx(0, r3core::layout::MSG_LANES));
    if a / 64 == LANE0_TOP / 64 {
        // the page of stack word 65,535 stays empty (see `LANE0_TOP`)
        false
    } else if b::dup_cell(a) || b::stream_tail(a) {
        true
    } else if (y0..y1).contains(&a) {
        b::y_virtual((a - y0) & ((1 << 13) - 1))
    } else {
        (y1..x0).contains(&a) || (x1..b::stream_base(0)).contains(&a) || (32 * ROWS..ZERO_FROM * ROWS).contains(&a)
    }
}

/// Stack word 65,535, the last word of half-slot 0: the level-0 fold of the opening multiplies the even lane of a pair
/// by `X` (`pcs::whir_lanes::Folded::at`), so after its six rounds half-slot 0 carries `X^6` and this word alone
/// gives the top coefficient of the folded lane's high part, which the compact front does not send
/// (`fs6::diet`, `WireWord::Zero`). It must be zero. Before D2 it was the input state of an unused sponge row; it is
/// a duplicated cell now, and its page takes no `com` page (`page_cell_free`; `place` asserts the word).
const LANE0_TOP: usize = ROWS - 1;

/// The share class of copy `c`'s source page `p`, if it has one (`SHARE_CLASS`).
fn share_class(c: usize, p: usize) -> Option<usize> {
    SHARE_CLASS[c].iter().find(|&&(first, pages, _)| (first..first + pages).contains(&p)).map(|x| x.2)
}

/// The move table is a placement: aligned pieces on free cells, every source page moved at most once a copy, and
/// a target page taken once, or by source pages of one share class: a pair (class 0: the same source page of the
/// two copies) or the pages of one constant group (class `g > 0`).
fn moves_ok() -> bool {
    // per target page: its first taker `(copy, source page, class)`
    let mut used: Vec<Option<(usize, usize, Option<usize>)>> = vec![None; 42 * ROWS / 64];
    let mut ok = true;
    for (copy, m) in MOVES.iter().enumerate() {
        let mut moved = vec![false; 14 * ROWS / 64];
        for &(src, dst, len) in m.iter() {
            ok &= len.is_power_of_two() && len >= 64 && src % len == 0 && dst % len == 0 && dst + len <= 42 * ROWS && src + len <= 14 * ROWS;
            if !ok {
                return false;
            }
            for j in (0..len).step_by(64) {
                let (sp, dp) = ((src + j) / 64, (dst + j) / 64);
                ok &= page_cell_free(64 * dp) && page_cell_free(64 * dp + 63) && !std::mem::replace(&mut moved[sp], true);
                let cls = share_class(copy, sp);
                ok &= match used[dp] {
                    None => {
                        used[dp] = Some((copy, sp, cls));
                        true
                    }
                    Some((c0, p0, Some(0))) => cls == Some(0) && c0 != copy && p0 == sp,
                    Some((_, _, Some(g))) => cls == Some(g),
                    Some((_, _, None)) => false,
                };
            }
        }
    }
    ok
}

/// Populate `ZERO_FROM` unrestricted halves, the zero halves (`ZERO_FROM .. 42`) and one 16-plane subfield half (42). Returns the
/// committed stack, the planes, and the logical sponge block: the first `2^21` words of the logical stack
/// `q ∘ dup_addr` (Lean `Lvm6.Dup.dupS`), which the sponge phase proves on.
pub fn place(mut logical: Vec<F64>) -> (Vec<F64>, Vec<u16>, Vec<F64>) {
    use r3core::layout::b;
    static OK: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    assert!(*OK.get_or_init(moves_ok), "relocated_b: MOVES is not a placement on free cells");
    // dev controls (`LVM6_B_CHECK` with `LVM6_B_TAMPER`): one word of the stack changed before the placement, which
    // must then abort: `share` a word of copy 1's first pair-shared page, `const` a word of copy 0's second range of
    // a constant group, `zero` a word of copy 0's first unmapped wide page
    if std::env::var_os("LVM6_B_CHECK").is_some() {
        let com_word = |copy: usize, page: usize| (32 + 2 * (64 * page / ROWS) + copy) * ROWS + 64 * page % ROWS;
        match std::env::var("LVM6_B_TAMPER").as_deref() {
            Ok("share") => {
                let &(p, _, _) = SHARE_CLASS[1].iter().find(|x| x.2 == 0).expect("a pair-shared page");
                logical[com_word(1, p) + 5].0 ^= 1;
            }
            Ok("const") => {
                let &(p, _, _) = SHARE_CLASS[0].iter().filter(|x| x.2 != 0).last().expect("a constant group");
                logical[com_word(0, p) + 5].0 ^= 1;
            }
            Ok("zero") => {
                let mut mapped = vec![false; 14 * ROWS / 64];
                MOVES[0].iter().for_each(|&(src, _, len)| mapped[src / 64..(src + len) / 64].fill(true));
                // page 688 heads a run of the zero class when the tables unmap it; else the first unmapped wide page
                let p = std::iter::once(688).chain(0..mapped.len()).find(|&p| !mapped[p] && !HALVES.contains(&(64 * p / ROWS))).expect("an unmapped wide page");
                logical[com_word(0, p) + 5].0 ^= 1;
            }
            _ => {}
        }
    }
    let mut out = vec![F64::ZERO; logical.len()];
    out[..32*ROWS].copy_from_slice(&logical[..32*ROWS]);
    // Y1: `Y` is virtual on the rows `x mod 2^12 < Y_VIRT` of each half (the claims read `S0` and the message of
    // the next row there, Lean `Lvm6PhBSp.yOfB`): those cells do not carry `Y`; pages land on them below
    for l in 0..25 {
        for h in 0..2 {
            let at = b::SP.y_idx(h << 12, l);
            // the precondition of dropping these cells: the next row continues the trace hash, so its input state
            // is this row's output plus its message (150,400 words in all; an honest stack always passes)
            let next = b::SP.sp_idx((h << 12) + 1, l);
            assert!(
                (0..b::Y_VIRT).all(|k| {
                    let m = if l < r3core::layout::MSG_LANES { logical[b::SP.m_idx(h, k + 1, l)].0 } else { 0 };
                    logical[at + k].0 == logical[next + k].0 ^ m
                }),
                "Y of a virtual row is not the next row's input state plus message (half {h}, lane {l})"
            );
            out[at..at + b::Y_VIRT].fill(F64::ZERO);
        }
    }
    // D2: the sponge rows `7680 … 8191` (half 1, rows `3584 … 4095`: copy 1's check of `σ_leaf`, the same signature
    // as copy 0's) of every `SP` state and `Y` lane repeat half 0's; the claims and copy 1's view read them there
    // (`layout::b::dup_addr`), and the cells take pages below (115,200 words; an honest stack always passes)
    let dup_rows = (1 << 13) - b::DUP_ROW0;
    for k in 0..b::DUP_SLOTS {
        let at = (k << 13) + b::DUP_ROW0;
        assert!(
            logical[at..at + dup_rows] == logical[at - 4096..at - 4096 + dup_rows],
            "sponge sub-slot {k}: the rows of copy 1's leaf signature differ from copy 0's"
        );
        out[at..at + dup_rows].fill(F64::ZERO);
    }
    // stage 3: the stream tails take pages too; they hold nothing before (the trace's messages end below them)
    for t in 0..2 {
        let at = b::stream_base(t);
        assert!(
            logical[at + b::STREAM_TAIL0..at + b::STREAM_TAIL1].iter().all(|w| w.0 == 0),
            "stream {t}: words above the sponge's messages and below the signatures must be zero"
        );
    }
    let mut planes = vec![0u16; ROWS];
    // stage 3: target pages already written (a later page of the same share class must equal what is there)
    let mut written = vec![false; 42 * ROWS / 64];
    for copy in 0..2 {
        let mut stored = vec![false; 14*ROWS/64];
        for &(src, dst, len) in MOVES[copy] {
            stored[src/64..(src+len)/64].fill(true);
            for j in (0..len).step_by(64) {
                let y = src+j;
                let physical = (32+2*(y/ROWS)+copy)*ROWS + y%ROWS;
                if std::mem::replace(&mut written[(dst+j)/64], true) {
                    assert!(
                        out[dst+j..dst+j+64] == logical[physical..physical+64],
                        "com page {} of copy {copy} differs from the page already placed on its cells (a share class of the move table)", y/64
                    );
                } else {
                    out[dst+j..dst+j+64].copy_from_slice(&logical[physical..physical+64]);
                }
            }
        }
        for (page, &copied) in stored.iter().enumerate() {
            if copied {continue}
            let y = page*64;
            let half = y/ROWS;
            let row = y%ROWS;
            let at = (32+2*half+copy)*ROWS+row;
            let chunk = &logical[at..at+64];
            if let Some(i) = HALVES.iter().position(|&h| h==half) {
                let plane = 8*copy+i;
                for (j, v) in chunk.iter().enumerate() {
                    assert!(v.0<=1, "nonbit in plane {plane} at row {}",row+j);
                    planes[row+j] |= (v.0 as u16) << plane;
                }
            } else {
                assert!(chunk.iter().all(|v| v.0==0), "unmapped wide page {page} of copy {copy} is not zero");
            }
        }
    }
    assert_eq!(out[LANE0_TOP].0, 0, "stack word 65,535 must be zero (the front's zero word: the folded lane's top coefficient)");
    // Y1, D2: the half-slots `ZERO_FROM .. 42` are zero (not sent: `fs6::sub32_l0::PB_L0_ZERO_MASK`)
    assert!(out[ZERO_FROM*ROWS..42*ROWS].iter().all(|w| w.0 == 0), "half-slots {ZERO_FROM}..42 must stay zero");
    for (row,&v) in planes.iter().enumerate() {
        out[42*ROWS+row]=F64(fs6::sub32_l0::expand32(v.into()));
    }
    // The logical sponge block `out[dup_addr(a)]`, `a < 2^21`, in the old stack's buffer: half-slots 0..24 (`SP`) and
    // 30, 31 (the streams) are as they were (a duplicated `SP` cell equals its twin, checked above); half-slots 25..29
    // are `out`'s (pages on the virtual `Y` rows and in the tails, `X`), with `Y`'s duplicated rows from their twins
    // (stage 3: and the streams with the pages in their tails)
    logical.truncate(32 * ROWS);
    logical[25 * ROWS..32 * ROWS].copy_from_slice(&out[25 * ROWS..32 * ROWS]);
    for k in 200..b::DUP_SLOTS {
        let at = (k << 13) + b::DUP_ROW0;
        logical.copy_within(at - 4096..at - 4096 + dup_rows, at);
    }
    (out, planes, logical)
}

/// E2 `place-direct`: [`MOVES`] as page writes, made once (input-independent). `writes`: the first taker of each
/// target page `(copy, com word, target word, words)`, consecutive pages merged into pieces of at most 4096 words;
/// `same`: a later page of a share class on a taken target `(copy, com page, first copy, first com page)`, in
/// [`place`]'s order (copy 0's moves, then copy 1's); `stored[copy][page]`: the page is moved.
struct PagePlan {
    writes: Vec<(usize, usize, usize, usize)>,
    same: Vec<(usize, usize, usize, usize)>,
    stored: [Vec<bool>; 2],
}

fn page_plan() -> &'static PagePlan {
    static PLAN: std::sync::OnceLock<PagePlan> = std::sync::OnceLock::new();
    PLAN.get_or_init(|| {
        let mut first: Vec<Option<(usize, usize)>> = vec![None; 42 * ROWS / 64];
        let (mut writes, mut same) = (Vec::<(usize, usize, usize, usize)>::new(), Vec::new());
        let mut stored = [vec![false; 14 * ROWS / 64], vec![false; 14 * ROWS / 64]];
        for copy in 0..2 {
            for &(src, dst, len) in MOVES[copy] {
                stored[copy][src / 64..(src + len) / 64].fill(true);
                for j in (0..len).step_by(64) {
                    let (sp, dp) = ((src + j) / 64, (dst + j) / 64);
                    if let Some((c0, p0)) = first[dp] {
                        same.push((copy, sp, c0, p0));
                        continue;
                    }
                    first[dp] = Some((copy, sp));
                    match writes.last_mut() {
                        Some((c, s, d, l)) if *c == copy && *s + *l == 64 * sp && *d + *l == 64 * dp && *l < 4096 => *l += 64,
                        _ => writes.push((copy, 64 * sp, 64 * dp, 64)),
                    }
                }
            }
        }
        PagePlan { writes, same, stored }
    })
}

/// E2 `place-direct`: a pointer the pool's tasks write through, each to its own disjoint range.
struct Shared<T>(*mut T);
unsafe impl<T> Sync for Shared<T> {}
impl<T> Shared<T> {
    #[inline(always)]
    fn at(&self, i: usize) -> *mut T {
        // SAFETY (callers): `i` is inside the buffer the pointer was taken from
        unsafe { self.0.add(i) }
    }
}

/// [`moves_ok`], once (as `place`'s own).
static MOVES_OK: std::sync::OnceLock<bool> = std::sync::OnceLock::new();

/// E2 `place-direct`: [`place`] with the copies' `com` half-slots read where they are, in the two copies' `P17`
/// stacks (`copies[c][stub_com + y]`, `y < 14 · 2^16`: the word `place` reads at `logical[comB c y]`, Lean
/// `Lvm6NodeBView.comB`), never copied into the logical stack. `stack` is the logical stack without them (its
/// half-slots `32 .. 64` zero) and becomes the committed stack in place: no second `2^22`-word stack is zeroed and no
/// `2^21` words are copied on one thread. Everything runs on the pool, and every check of [`place`] is kept with its
/// message (the Y1 and D2 preconditions, the stream tails, the share classes, the plane bits, the unmapped pages, word
/// 65,535 and the zero half-slots). The copies' stacks are released once their pages are placed, before the logical
/// sponge block is made. Returns what [`place`] returns for the logical stack with the `com` half-slots: the
/// committed stack, the planes and the logical sponge block (the committed stack's first `2^21` words read through
/// `dup_addr`, Lean `Lvm6.Dup.dupS`).
pub fn place_direct(mut stack: Vec<F64>, copies: [Vec<F64>; 2], stub_com: usize) -> (Vec<F64>, Vec<u16>, Vec<F64>) {
    use r3core::layout::b;
    assert!(*MOVES_OK.get_or_init(moves_ok), "relocated_b: MOVES is not a placement on free cells");
    assert_eq!(stack.len(), 64 * ROWS);
    let [mut s0, mut s1] = copies;
    assert!(s0.len() >= stub_com + 14 * ROWS && s1.len() >= stub_com + 14 * ROWS);
    // dev controls (`LVM6_B_CHECK` with `LVM6_B_TAMPER`), as in [`place`]: the same `com` word changed, here in its
    // copy's stack (copy `c`'s page `p` is `copies[c][stub_com + 64 p ..]`)
    if std::env::var_os("LVM6_B_CHECK").is_some() {
        match std::env::var("LVM6_B_TAMPER").as_deref() {
            Ok("share") => {
                let &(p, _, _) = SHARE_CLASS[1].iter().find(|x| x.2 == 0).expect("a pair-shared page");
                s1[stub_com + 64 * p + 5].0 ^= 1;
            }
            Ok("const") => {
                let &(p, _, _) = SHARE_CLASS[0].iter().filter(|x| x.2 != 0).last().expect("a constant group");
                s0[stub_com + 64 * p + 5].0 ^= 1;
            }
            Ok("zero") => {
                let mut mapped = vec![false; 14 * ROWS / 64];
                MOVES[0].iter().for_each(|&(src, _, len)| mapped[src / 64..(src + len) / 64].fill(true));
                let p = std::iter::once(688).chain(0..mapped.len()).find(|&p| !mapped[p] && !HALVES.contains(&(64 * p / ROWS))).expect("an unmapped wide page");
                s0[stub_com + 64 * p + 5].0 ^= 1;
            }
            _ => {}
        }
    }
    let plan = page_plan();
    let dup_rows = (1 << 13) - b::DUP_ROW0;
    const PIECE: usize = 1 << 16;
    // phase 1 (reads the logical stack): the Y1, D2 and stream-tail preconditions of [`place`]
    {
        let logical = &stack[..];
        parallel::for_each(50 + b::DUP_SLOTS + 2, |i| {
            if i < 50 {
                let (l, h) = (i / 2, i % 2);
                let at = b::SP.y_idx(h << 12, l);
                let next = b::SP.sp_idx((h << 12) + 1, l);
                assert!(
                    (0..b::Y_VIRT).all(|k| {
                        let m = if l < r3core::layout::MSG_LANES { logical[b::SP.m_idx(h, k + 1, l)].0 } else { 0 };
                        logical[at + k].0 == logical[next + k].0 ^ m
                    }),
                    "Y of a virtual row is not the next row's input state plus message (half {h}, lane {l})"
                );
            } else if i < 50 + b::DUP_SLOTS {
                let k = i - 50;
                let at = (k << 13) + b::DUP_ROW0;
                assert!(
                    logical[at..at + dup_rows] == logical[at - 4096..at - 4096 + dup_rows],
                    "sponge sub-slot {k}: the rows of copy 1's leaf signature differ from copy 0's"
                );
            } else {
                let t = i - 50 - b::DUP_SLOTS;
                let at = b::stream_base(t);
                assert!(
                    logical[at + b::STREAM_TAIL0..at + b::STREAM_TAIL1].iter().all(|w| w.0 == 0),
                    "stream {t}: words above the sponge's messages and below the signatures must be zero"
                );
            }
        });
    }
    // phase 2: the virtual `Y` rows and the duplicated rows zeroed (as [`place`] zeroes them in its copy); pages land
    // on some of them below
    {
        let out = Shared(stack.as_mut_ptr());
        parallel::for_each(50 + b::DUP_SLOTS, |i| {
            let (at, len) = if i < 50 { (b::SP.y_idx((i % 2) << 12, i / 2), b::Y_VIRT) } else { (((i - 50) << 13) + b::DUP_ROW0, dup_rows) };
            // SAFETY: the virtual rows of one `Y` lane half, or the duplicated rows of one sub-slot: disjoint ranges
            unsafe { std::ptr::write_bytes(out.at(at), 0, len) };
        });
    }
    // phase 3: the moves' first takers write their pages; a later page of a share class must equal the first one;
    // the pages no move takes are checked (zero) or packed into the planes (bits), 4096 rows a task
    let mut planes = vec![0u16; ROWS];
    {
        let srcs: [&[F64]; 2] = [&s0, &s1];
        let com = |copy: usize, page: usize| &srcs[copy][stub_com + 64 * page..stub_com + 64 * page + 64];
        let out = Shared(stack.as_mut_ptr());
        let pl = Shared(planes.as_mut_ptr());
        let (n_w, n_s) = (plan.writes.len(), plan.same.len().div_ceil(64));
        const RP: usize = 64;
        parallel::for_each(n_w + n_s + ROWS / (64 * RP), |i| {
            if i < n_w {
                let (c, src, dst, len) = plan.writes[i];
                // SAFETY: first takers' targets are distinct pages below half-slot 42 (`moves_ok`)
                unsafe { std::ptr::copy_nonoverlapping(srcs[c].as_ptr().add(stub_com + src), out.at(dst), len) };
            } else if i < n_w + n_s {
                let lo = 64 * (i - n_w);
                for &(copy, p, c0, p0) in &plan.same[lo..(lo + 64).min(plan.same.len())] {
                    assert!(
                        com(c0, p0) == com(copy, p),
                        "com page {p} of copy {copy} differs from the page already placed on its cells (a share class of the move table)"
                    );
                }
            } else {
                let rp0 = (i - n_w - n_s) * RP;
                // SAFETY: rows `64 rp0 .. 64 (rp0 + RP)` of the planes, this task's alone
                let pp = unsafe { std::slice::from_raw_parts_mut(pl.at(64 * rp0), 64 * RP) };
                for copy in 0..2 {
                    for half in 0..14 {
                        for rp in rp0..rp0 + RP {
                            let page = half * (ROWS / 64) + rp;
                            if plan.stored[copy][page] {
                                continue;
                            }
                            let row = 64 * rp;
                            let chunk = com(copy, page);
                            if let Some(i) = HALVES.iter().position(|&h| h == half) {
                                let plane = 8 * copy + i;
                                for (j, v) in chunk.iter().enumerate() {
                                    assert!(v.0 <= 1, "nonbit in plane {plane} at row {}", row + j);
                                    pp[row - 64 * rp0 + j] |= (v.0 as u16) << plane;
                                }
                            } else {
                                assert!(chunk.iter().all(|v| v.0 == 0), "unmapped wide page {page} of copy {copy} is not zero");
                            }
                        }
                    }
                }
            }
        });
    }
    // the copies' stacks are dead: released before the logical sponge block is allocated
    primitives::release::give(s0);
    primitives::release::give(s1);
    assert_eq!(stack[LANE0_TOP].0, 0, "stack word 65,535 must be zero (the front's zero word: the folded lane's top coefficient)");
    // phase 4: the zero half-slots checked, and the planes expanded into half-slot 42
    {
        let n_z = (42 - ZERO_FROM) * ROWS / PIECE;
        let (lo, hi) = stack.split_at_mut(42 * ROWS);
        let lo = &*lo;
        let lane = Shared(hi.as_mut_ptr());
        let planes = &planes;
        parallel::for_each(n_z + ROWS / 4096, |i| {
            if i < n_z {
                let at = ZERO_FROM * ROWS + i * PIECE;
                assert!(lo[at..at + PIECE].iter().all(|w| w.0 == 0), "half-slots {ZERO_FROM}..42 must stay zero");
            } else {
                let r0 = (i - n_z) * 4096;
                for (r, &v) in planes[r0..r0 + 4096].iter().enumerate() {
                    // SAFETY: rows `r0 .. r0 + 4096` of half-slot 42, this task's alone
                    unsafe { *lane.at(r0 + r) = F64(fs6::sub32_l0::expand32(v.into())) };
                }
            }
        });
    }
    // phase 5: the logical sponge block, the committed stack's first `2^21` words read through `dup_addr`: as
    // [`place`] makes it (`SP` as it was, a duplicated cell equal to its twin as checked; half-slots `25 .. 32` as
    // placed, `Y`'s duplicated rows from their twins), here 8 sub-slots of `2^13` words a task
    // SAFETY: every word is written below before it is read
    let mut sp_block: Vec<F64> = unsafe { primitives::uninit_vec(32 * ROWS) };
    {
        let q = &stack[..32 * ROWS];
        let spb = Shared(sp_block.as_mut_ptr());
        parallel::for_each(32 * ROWS / (8 << 13), |t| {
            for k in 8 * t..8 * t + 8 {
                let at = k << 13;
                // SAFETY: sub-slot `k` of the logical sponge block, this task's alone
                unsafe {
                    if k < b::DUP_SLOTS {
                        std::ptr::copy_nonoverlapping(q.as_ptr().add(at), spb.at(at), b::DUP_ROW0);
                        std::ptr::copy_nonoverlapping(q.as_ptr().add(at + b::DUP_ROW0 - 4096), spb.at(at + b::DUP_ROW0), dup_rows);
                    } else {
                        std::ptr::copy_nonoverlapping(q.as_ptr().add(at), spb.at(at), 1 << 13);
                    }
                }
            }
        });
    }
    (stack, planes, sp_block)
}

/// Stage 3: a copy's view reads its stream half-slot whole (Lean `Lvm6NodeBView.viewB`, the `STREAM` window), the
/// pages in its tail included, and `Q`'s `sflat` region covers the window: the copy's assignment `z` takes the
/// placed stack's words there (`Q` references none of them, so no constraint moves; the region sum does).
/// Returns the number of nonzero words set.
pub fn mirror_stream_tails(circ: &Circuit, placed: &[F64], z: [&mut [F64]; 2]) -> usize {
    use r3core::layout::b;
    let mut n = 0;
    for (t, z) in z.into_iter().enumerate() {
        for r in circ.regs.iter().filter(|r| r.src.committed() && r.src != Src::Com) {
            for i in 0..r.len() {
                let Some(a) = b::reloc_opt(t, r.stack_idx(i)) else { continue };
                if b::stream_tail(a) {
                    assert_eq!(r.src, Src::Sflat, "only the flat stream's region covers a stream tail");
                    assert_eq!(z[r.base + i].0, 0, "copy {t}: the assignment's stream tail holds nothing before the mirror");
                    z[r.base + i] = placed[a];
                    n += usize::from(placed[a].0 != 0);
                }
            }
        }
    }
    n
}

pub fn plane_values(r: &[F128], planes: &[u16]) -> [F128;16] {
    let eq=eq_table(&r[..16]);
    let mut slices=[F128::ZERO;16];
    for (&word,&e) in planes.iter().zip(&eq) {
        let mut bits=word;
        while bits!=0 {
            slices[bits.trailing_zeros() as usize]+=e;
            bits&=bits-1;
        }
    }
    slices
}

/// The planes' part of the region total at `r = r_y ‖ t` (Lean `wBitEval`): plane `8·copy + i` holds the bits of
/// copy `copy`'s half-slot `HALVES[i]`.
pub fn plane_correction(r: &[F128], slices: &[F128;16]) -> F128 {
    let mut correction=F128::ZERO;
    for copy in 0..2 {
        for (plane, &half) in HALVES.iter().enumerate() {
            correction+=eq_bits(&r[16..],half+(copy<<5))*slices[8*copy+plane];
        }
    }
    correction
}

/// RF6 (Lean `Lvm6PhBClaims`, the plane bundle): the planes' part of the region total as a bit claim on half-slot 42 at
/// `r[..16]`: `Σ_z ξ_z·Σ_u eq(r[..16], u)·bit_z(q(42·2^16 + u)) = v_W`, with `ξ_z = Σ_{j<16} D_{j,z}·κ_j`,
/// `κ_{8c+i} = eq_bits(r[16..], HALVES[i] + 32c)` and `D_{j,z}` = bit `j` of `INVERSE64[z]` (plane `j` of a word `a`
/// is coordinate `j` of `contract64(a)`, an `F₂`-linear form in `a`'s bits). `slices` are the sixteen plane slices at
/// `r[..16]`; the claim carries the lane's 64 standard bit slices (prover side).
pub fn plane_bits(r: &[F128], slices: &[F128; 16]) -> r3core::frob::BitClaim {
    let mut kappa = [F128::ZERO; 16];
    for copy in 0..2 {
        for (i, &half) in HALVES.iter().enumerate() {
            kappa[8 * copy + i] = eq_bits(&r[16..], half + (copy << 5));
        }
    }
    let omega: Vec<F128> = (0..64)
        .map(|z| (0..16).fold(F128::ZERO, |a, j| if fs6::sub32_l0::INVERSE64[z] >> j & 1 == 1 { a + kappa[j] } else { a }))
        .collect();
    let std_slices: Vec<F128> = (0..64)
        .map(|k| slices.iter().zip(fs6::sub32_l0::BASIS32).fold(F128::ZERO, |a, (&v, b)| if b >> k & 1 != 0 { a + v } else { a }))
        .collect();
    let value = plane_correction(r, slices);
    assert_eq!(
        omega.iter().zip(&std_slices).fold(F128::ZERO, |a, (&w, &s)| a + w * s),
        value,
        "the plane claim's bit weights against the lane's standard slices give v_W"
    );
    r3core::frob::BitClaim { off: 42, point: r[..16].to_vec(), omega, value, slices: std_slices, dup: false }
}

/// RF6: the region claim alone (its value is `sum + v_W`, `v_w` the planes' part as sent).
pub fn region_claim(circ: &Circuit, r: &[F128], sum: F128, v_w: F128) -> PClaim {
    let [region, _] = claims_with(circ, r, sum, v_w, None);
    region
}

pub fn claims(circ: &Circuit, r: &[F128], sum: F128, slices: [F128;16]) -> [PClaim; 2] {
    claims_with(circ, r, sum, plane_correction(r, &slices), Some(slices))
}

fn claims_with(circ: &Circuit, r: &[F128], sum: F128, correction: F128, slices: Option<[F128; 16]>) -> [PClaim; 2] {
    let slices = slices.unwrap_or([F128::ZERO; 16]);
    let mut terms=Vec::new();
    for g in r3typed::prove::regions_b(circ) {
        if g.src!=Src::Com {
            terms.push((g.stack0,r[..g.log].to_vec(),eq_bits(&r[g.log..],g.base>>g.log)));
        }
    }
    for copy in 0..2 {
        for &(from,to,len) in MOVES[copy] {
            let b=len.trailing_zeros() as usize;
            let y=from+(copy<<21);
            // a piece below 2^10 words (the virtual-`Y` cells, the duplicated rows): its 2^10-word block with the
            // target's bits as selector coordinates (`eq(1, ·)` is the bit), so that pieces at the same place of
            // their blocks share one row pattern in the opening's batch
            let mut point=r[..b].to_vec();
            point.extend((b..10).map(|i| if to>>i&1==1 {F128::ONE} else {F128::ZERO}));
            terms.push((to>>point.len()<<point.len(),point,eq_bits(&r[b..],y>>b)));
        }
    }
    let std_slices=(0..64).map(|k| {
        slices.iter().zip(fs6::sub32_l0::BASIS32).fold(F128::ZERO,|a,(&v,b)| if b>>k&1!=0 {a+v} else {a})
    }).collect();
    [PClaim::points("relocated typed region",0,22,sum+correction,terms),
      PClaim::ring("sixteen packed bit planes",42,r[..16].to_vec(),std_slices,0)]
}
